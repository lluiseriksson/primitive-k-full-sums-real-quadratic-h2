"""Ordered quadratic arithmetic, unit sieve, and independent small joins."""
from math import gcd, isqrt
from bounds import check, limits

UNITS = {40:(3,1),60:(4,1),65:(7,2),85:(4,1),104:(5,1)}
ONE,ZERO = (1,0),(0,0)


def neg(x):
    return -x[0],-x[1]


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def mul(d,x,y):
    (a,b),(u,v) = x,y
    return a*u+d//4*b*v,a*v+b*u+d%2*b*v


def bar(d,x):
    return x[0]+d%2*x[1],-x[1]


def norm(d,x):
    a,b = x
    return a*a+d%2*a*b-d//4*b*b


def sign(d,x):
    a,b = 2*x[0]+d%2*x[1],x[1]
    if b==0:
        return (a>0)-(a<0)
    if a*b>=0:
        return 1 if b>0 else -1
    return 1 if (a*a>d*b*b)==(a>0) else -1


def absolute(d,x):
    return x if sign(d,x)>=0 else neg(x)


def maxima(d,triple):
    def bigger(x,y):
        return x if sign(d,add(x,neg(y)))>=0 else y
    u,v = ZERO,ZERO
    for x in triple:
        u,v = bigger(u,absolute(d,x)),bigger(v,absolute(d,bar(d,x)))
    return u,v


def height2(d,triple):
    return mul(d,*maxima(d,triple))


def inside(d,triple,s):
    return sign(d,add(height2(d,triple),(-(1<<(2*s)),0)))<=0


def inverse(d,e):
    return bar(d,e) if norm(d,e)==1 else neg(bar(d,e))


def orbit(d,triple):
    e = UNITS[d]
    u,v = maxima(d,triple)
    check(u!=ZERO,'zero triple')
    while sign(d,add(mul(d,e,u),neg(v)))<0 or sign(d,add(u,neg(mul(d,e,v))))>=0:
        unit = e if sign(d,add(u,neg(v)))<0 else inverse(d,e)
        triple = tuple(mul(d,x,unit) for x in triple)
        u,v = maxima(d,triple)
    return max(tuple(sorted(triple)),tuple(sorted(map(neg,triple))))


def coprime(d,x,y):
    (a,b),(u,v) = x,y
    return gcd(norm(d,x),norm(d,y),a*v-b*u,a*(u+d%2*v)-d//4*b*v)==1


def primes(limit):
    flag = bytearray([1])*(limit+1)
    for p in range(2,limit+1):
        if flag[p]:
            yield p
            if p*p<=limit:
                flag[p*p::p] = bytes((limit-p*p)//p+1)


def splitting(d,p):
    if p==2:
        return 1 if d%8==1 else 0 if d%2==0 else -1
    v = pow(d,(p-1)//2,p)
    return -1 if v==p-1 else v


def iroot(x,e):
    a,b = 0,1<<((x.bit_length()+e-1)//e)
    while a+1<b:
        u = (a+b)//2
        if u**e<=x:
            a = u
        else:
            b = u
    return a


def orders(d,x):
    """Positive ideal valuations via norm and rational content."""
    from sympy import factorint
    check(x!=ZERO,'zero')
    g = gcd(*x)
    out = []
    for p,e in factorint(abs(norm(d,x))).items():
        c = 0
        while g%p==0:
            c += 1
            g //= p
        kind = splitting(d,p)
        if kind==1:
            check(e>=2*c,'split')
            out.extend(u for u in (c,e-c) if u)
        elif kind<0:
            check(e==2*c,'inert')
            out.append(c)
        else:
            check(e in (2*c,2*c+1),'ramified')
            out.append(e)
    check(g==1,'content')
    return sorted(out)


def depth(d,t):
    return min((v for x in t for v in orders(d,x)),default=None)


def genus(d,p):
    m = 13 if d==104 else 5
    return int(p==m or pow(p,m//2,m)!=1)


def euler(d,k,s,hist=None):
    cap = 1<<(2*s)
    limit = iroot(cap,k)
    fs = []
    for p in primes(limit):
        v = splitting(d,p)
        if v<0:
            if p*p<=limit:
                fs.append((p*p,0))
        else:
            fs.extend([(p,genus(d,p))]*(1+v))
    fs.sort()
    terms = [(q**k,q,b) for q,b in fs]
    count = principal = total = 0
    def visit(i,n,bit):
        nonlocal count,principal,total
        count += 1
        if not bit:
            principal += 1
            total += n
            if hist is not None:
                hist[n] -= 1
        for j in range(i,len(terms)):
            u,q,b = terms[j]
            y = n*u
            if y>cap:
                break
            c = bit ^ ((k%2)*b)
            while y<=cap:
                visit(j+1,y,c)
                y *= q
                c ^= b
    visit(0,1,0)
    return len(fs),count,principal,total%(1<<64)


def anchor(d,x,B):
    e = UNITS[d]
    inv = inverse(d,e)
    x = absolute(d,x)
    check(x!=ZERO,'zero anchor')
    while sign(d,add(x,(-B,0)))<0:
        x = mul(d,x,e)
    while sign(d,add(mul(d,x,inv),(-B,0)))>=0:
        x = mul(d,x,inv)
    return x


def brute(d,k,s):
    # Enumerate integers in a box containing a balanced common translate.
    B = 1<<s
    R = 5*B
    box = set()
    for b in range(-R//3,R//3+1):
        for a in range(-2*R,2*R+1):
            x = a,b
            if 1<=abs(norm(d,x))<=B*B and all(
                    sign(d,add(v,(-R,0)))<=0 for v in maxima(d,(x,))):
                if all(v>=k for v in orders(d,x)):
                    box.add(x)
    hits = set()
    for x in box:
        for y in box:
            z = neg(add(x,y))
            if z in box and coprime(d,x,y) and inside(d,(x,y,z),s):
                hits.add(orbit(d,(x,y,z)))
    return {anchor(d,x,B) for x in box},hits
def residual(n):
    check(n>0,'positive norm')
    for p in primes(20000):
        if n==1:
            return True
        if p**10>n:
            return any(iroot(n,j)**j==n for j in range(5,n.bit_length()))
        e = 0
        while n%p==0:
            e += 1
            n //= p
        if 0<e<5:
            return False
    raise ArithmeticError('trial bound')


def unit_sieve(d):
    e = UNITS[d]
    check(abs(norm(d,e))==1 and sign(d,add(e,(-1,0)))==1,'unit')
    for b in range(1,7):
        for delta in (-4,4):
            u = d*b*b+delta
            r = isqrt(u)
            if r*r==u and (r-d%2*b)%2==0:
                x = (r-d%2*b)//2,b
                check(sign(d,add(x,neg(e)))>=0,'fundamental')
    check(sign(d,add(e,(-40,0)))<0,'unit size')
    s = limits(d,5)[1]
    n,x = 0,ONE
    out,survivors = set(),[]
    while sign(d,add(x,(-(1<<(2*s)),0)))<0:
        for sigma,y in [(1,x),(-1,neg(x))]:
            t = (ONE,y,neg(add(ONE,y)))
            if t[2]==ZERO:
                continue
            a = abs(norm(d,t[2]))
            if residual(a):
                survivors.append((n,sigma,a))
                e0 = depth(d,t)
                if (e0 is None or e0>=5) and sign(d,add(height2(d,t),(-(1<<(2*s)),0)))<0:
                    out.add(orbit(d,t))
        x = mul(d,x,e)
        n += 1
    return n,survivors,out


