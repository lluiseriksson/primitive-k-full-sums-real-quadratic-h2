"""Full, exact replay, including the independent ideal counts and small boxes."""
from collections import Counter
from functools import cache
from math import gcd
from pathlib import Path
from struct import iter_unpack
from subprocess import run
from tempfile import TemporaryDirectory
import bounds
from bounds import check, FIELDS
from arithmetic import (UNITS,sign,mul,ZERO,add,coprime,depth,euler,height2,inside,norm,orbit,
                        brute,unit_sieve,primes,iroot,orders,neg,ONE)

HERE = Path(__file__).resolve().parent
BITS = 41


def build(tmp):
    path = str(Path(tmp).joinpath('join'))
    run(['g++','-std=c++20','-O3','-Wall','-Wextra','-Werror',
         '-ftrapv',str(HERE.joinpath('join.cpp')),'-o',path],check=True)
    return path


@cache
def good_content(d,k,g):
    if not 1<=g<=1<<BITS:
        return False
    while (r:=gcd(g,d))>1:
        g //= r
    for p in primes(iroot(g,k)):
        if g%p==0:
            if g%(p**k):
                return False
            while g%p==0:
                g //= p
    return g==1


def validate(d,k,b,data,small=False):
    seen,hist = set(),Counter()
    cutoff = 1<<b
    u,v = mul(d,UNITS[d],(cutoff,0))
    for a,c in iter_unpack('=qq',data):
        x = a,c
        check(x not in seen,'duplicate anchor')
        seen.add(x)
        check(sign(d,(a-cutoff,c))>=0 and sign(d,(u-a,v-c))>0,'anchor range')
        check(good_content(d,k,gcd(a,c)),'coordinate content')
        hist[abs(norm(d,x))] += 1
    if not small:
        seen.clear()
    totals = euler(d,k,b,hist)
    check(not any(hist.values()),'ideal counts by norm')
    return totals,seen


def read(d,k,b,output,counts):
    *lines,last = output.splitlines()
    tag,*values = last.split()
    r,K,s,p,n,m,digest,pairs,hits,raw = map(int,values)
    check(tag=='join' and (r,K,s)==(d,k,b),'identity')
    check((p,n,m,digest)==counts,'Euler comparison')
    check(raw==len(lines) and raw<=hits<=pairs,'join counters')
    classes = set()
    for line in lines:
        tag,*coords = line.split()
        check(tag=='hit' and len(coords)==6,'hit format')
        t = tuple(tuple(map(int,coords[j:j+2])) for j in (0,2,4))
        check(ZERO not in t and add(t[0],add(*t[1:]))==ZERO,'sum')
        check(all(coprime(d,t[i],t[i-1]) for i in range(3)),'primitive')
        u = orbit(d,t)
        check(height2(d,t)==height2(d,u),'invariant')
        order = depth(d,u)
        check(order is None or order>=k,'positive ideal orders')
        if inside(d,u,b):
            classes.add(u)
    return classes


def execute(cmd,d,k,s):
    with TemporaryDirectory() as work:
        path = Path(work).joinpath('anchors')
        out = run([cmd,str(d),str(k),str(s),str(path)],capture_output=True,check=True,text=True).stdout
        return out,path.read_bytes()


def window(d,k,s,out,data):
    counts,anchors = validate(d,k,s,data,s<10)
    hits = read(d,k,s,out,counts)
    if s<10:
        brute_anchors,brute_hits = brute(d,k,s)
        check(anchors==brute_anchors,'brute anchors')
        check(hits==brute_hits,'brute triples')
        print('box',d,k,s,len(anchors),len(hits))
    else:
        expected = {orbit(60,(ONE,(31,8),(-32,-8)))} if d==60 else set()
        check(hits==expected,'catalogue')
        print(out,end='')
        for t in sorted(hits):
            print('orbit',t,'depth',depth(d,t),'height2',height2(d,t))


def run_all(cmd,stored=None):
    bounds.verify()
    for d in FIELDS:
        j,survivors,hits = unit_sieve(d)
        print('units',d,j,survivors)
        check(hits==({orbit(60,(ONE,(31,8),(-32,-8)))} if d==60 else set()),'units')
        z = ONE
        examples = []
        for m in range(25):
            for eta,y in [(1,z),(-1,neg(z))]:
                x = add(ONE,y)
                if x!=ZERO and min(o:=orders(d,x),default=100)>=2:
                    examples.append((m,eta,o))
            z = mul(d,z,UNITS[d])
        print('squareful through exponent 24',d,examples)
        for k,b in [(2,4),(2,5),(3,5),(4,5),(5,5),(5,6)]:
            window(d,k,b,*execute(cmd,d,k,b))
        if stored:
            window(d,5,BITS,(stored/f'{d}.txt').read_text(),(stored/f'{d}.bin').read_bytes())
        else:
            window(d,5,BITS,*execute(cmd,d,5,BITS))


if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        run_all(build(tmp))
