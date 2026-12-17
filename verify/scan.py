"""Enumerate signed reduced forms and walk every proper cycle."""
from math import gcd, isqrt
from itertools import count


def fundamental(d):
    if d % 4 == 1:
        n = d
    elif d % 16 in (8, 12):
        n = d // 4
    else:
        return False
    return n > 1 and all(n % (i*i) for i in range(2, isqrt(n)+1))


def cycles(d):
    s = isqrt(d)
    forms = set()
    for b in range(1, s+1):
        for a in range(-s, s+1):
            if s-b < 2*abs(a) <= s+b and (b*b-d) % (4*a) == 0:
                c = (b*b-d)//(4*a)
                assert a*c < 0 and gcd(a, b, c) == 1
                forms.add((a,b,c))
    out = []
    while forms:
        start = min(forms)
        f = start
        row = []
        while True:
            forms.remove(f)
            row.append(f)
            a,b,c = f
            B = 2*abs(c)*((s+b)//(2*abs(c))) - b
            f = c,B,(B*B-d)//(4*c)
            if f == start:
                break
        out.append(row)
    return out


def unit(d):
    for y in count(1):
        for n in (-1, 1):
            x = isqrt(d*y*y+4*n)
            if x*x == d*y*y+4*n:
                return x,y,n


def scan(limit):
    for d in range(2,limit+1):
        if fundamental(d):
            cs = cycles(d)
            x,y,n = unit(d)
            i = 1 if n == -1 else 2
            assert len(cs) and len(cs) % i == 0
            yield d,len(cs)//i,len(cs),x,y,n,cs


if __name__ == '__main__':
    print('D h h+ x y N cycles')
    for row in scan(120):
        print(*row)
