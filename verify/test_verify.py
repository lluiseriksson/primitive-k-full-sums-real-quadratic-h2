"""Adversarial tests for local orders, inclusions, and the two implementations."""
import itertools
from fractions import Fraction as F
import subprocess
from struct import pack
import pytest
import arithmetic as a
import bounds as h
import run as v
import scan


@pytest.fixture(scope='session')
def binary(tmp_path_factory):
    return v.build(tmp_path_factory.mktemp('cpp'))


@pytest.mark.parametrize('d,k,b',list(itertools.product(h.FIELDS,(2,3,5),(3,5))))
def test_complete_sets(binary,d,k,b):
    out,data = v.execute(binary,d,k,b)
    v.window(d,k,b,out,data)


@pytest.mark.parametrize('args',[('41','5','3'),('40','1','5'),('60','5','0'),
    ('60','5','43'),('60','2','10'),('65','5','5oops'),('85','5','-1'),
    ('85','5','99999999999'),('104',),('60','5','')])
def test_bad_arguments(binary,args,tmp_path):
    p = subprocess.run([binary,*args],capture_output=True,cwd=tmp_path)
    assert p.returncode!=0


@pytest.mark.parametrize('d',h.FIELDS)
def test_unit_range(d):
    n,c,u = a.unit_sieve(d)
    assert n=={40:52,60:54,65:38,85:49,104:48}[d]
    assert c=={60:[(2,1,64)],65:[(2,-1,256)]}.get(d,[])
    assert len(u)==int(d==60)
    x = a.ONE
    for _ in range(n-1):
        x = a.mul(d,x,a.UNITS[d])
    assert a.sign(d,a.add(x,(-2**159,0)))<0


@pytest.mark.parametrize('d',h.FIELDS)
def test_orbit_boundaries(d):
    t = (a.ONE,a.ONE,(-2,0))
    assert a.inside(d,t,1) and not a.inside(d,t,0)
    e = a.UNITS[d]
    u = a.ONE
    for _ in range(50):
        u = a.mul(d,u,e)
    for w in (u,a.neg(u),a.bar(d,u),a.neg(a.bar(d,u))):
        y = tuple(a.mul(d,w,x) for x in reversed(t))
        assert a.height2(d,y)==(4,0)
        assert a.orbit(d,y)==a.orbit(d,t)
        assert a.anchor(d,w,1)==a.ONE
        assert a.anchor(d,a.mul(d,w,(32,0)),32)==(32,0)


@pytest.mark.parametrize('d',h.FIELDS)
def test_caps(d):
    n,C = h.reciprocal(d)
    assert (n,C)=={40:(56,1075),60:(66,1488),65:(64,1417),85:(42,961),104:(64,1415)}[d]
    assert h.limits(d,5)[1]>41>h.limits(d,6)[1]
    assert all(h.cap(d,j)>h.cap(d,j+1) for j in range(5,100))
    assert n*h.gap(d)<2*h.S*h.cap(d,n)
    assert all((j-1)*h.cap(d,j)<C for j in range(5,n+1))


@pytest.mark.parametrize('d',h.FIELDS)
def test_local_class(d):
    p = 3 if d==85 else 2
    delta = {65:(4,1),85:(3,1)}.get(d,(2,0))
    assert a.genus(d,p)==1
    assert a.orders(d,delta)==[2]
    assert a.orders(d,a.mul(d,delta,delta))==[4]
    assert a.coprime(d,delta,a.bar(d,delta))==(d in (65,85))
    assert a.orders(d,(2,0))==([1,1] if d==65 else [1] if d==85 else [2])


@pytest.mark.parametrize('d,x,result',[(60,(3,-1),[1,1]),(60,(8,0),[6]),
    (65,(16,0),[4,4]),(65,(8,2),[1,3]),(85,(5,1),[2]),(85,(-3,-1),[2]),
    (85,(9,0),[2,2]),(40,(6,0),[1,1,2]),(104,(0,1),[1,1])])
def test_orders(d,x,result):
    assert a.orders(d,x)==result


def test_split_norm_trap():
    assert a.residual(256)
    assert a.depth(65,(a.ONE,(-113,-32),(112,32)))==4
    assert a.coprime(85,(5,1),(-3,-1))
    assert not a.coprime(85,(5,1),(3,0))
    assert not v.good_content(65,5,16)
    assert v.good_content(60,5,8)


@pytest.mark.parametrize('d,ok',[(1,False),(4,False),(9,False),(20,False),
    (40,True),(45,False),(60,True),(64,False),(105,True),(120,True)])
def test_fundamental(d,ok):
    assert scan.fundamental(d)==ok


def test_ordering():
    rows=list(scan.scan(120))
    assert len(rows)==36
    assert [(d,n,e) for d,h,n,_,_,e,_ in rows if h==2]==[
        (40,2,-1),(60,4,1),(65,2,-1),(85,2,-1),(104,2,-1),(105,4,1),(120,4,1)]
    assert rows[2][:3]==(12,1,2)


@pytest.mark.parametrize('mutation',['duplicate','truncated','missing','zero','negative','upper'])
def test_bad_anchor(binary,mutation):
    _,data=v.execute(binary,60,5,5)
    corrupt={'duplicate':data+data[:16],'truncated':data[:-1],'missing':data[16:],
             'zero':pack('=qq',0,0),'negative':pack('=qq',-32,0),'upper':pack('=qq',128,32)}
    from struct import error
    with pytest.raises((ArithmeticError,error)):
        v.validate(60,5,5,corrupt[mutation])


@pytest.mark.parametrize('index',[0,1,2,3,4,5,6,7,10])
def test_wrong_report(binary,index):
    out,_=v.execute(binary,60,5,5)
    *lines,last=out.splitlines()
    row=last.split()
    row[index]='0'
    with pytest.raises(ArithmeticError):
        v.read(60,5,5,'\n'.join(lines+[' '.join(row)]),a.euler(60,5,5))


@pytest.mark.parametrize('line',['hit 0 0 0 0 0 0','hit 1 0 2 0 -4 0','hit 2 0 2 0 -4 0',
                                 'hit 1 0 1 0 -2 0','hit 1','bad 1 0 31 8 -32 -8'])
def test_false_hit(binary,line):
    out,_=v.execute(binary,60,5,5)
    with pytest.raises(ArithmeticError):
        v.read(60,5,5,line+'\n'+out.splitlines()[-1],a.euler(60,5,5))


@pytest.mark.parametrize('x',[0,-1,-17])
def test_domain(x):
    with pytest.raises(ArithmeticError):
        h.logq(F(x))
    with pytest.raises(ArithmeticError):
        a.residual(x)


def test_log_reciprocity():
    for x in (F(17,2),F(2),F(81,80),F(13,16)):
        lo,hi=h.logq(x)
        assert h.logq(1/x)==(-hi,-lo)
        assert 0<hi-lo<F(1,10**24)


def test_no_zero():
    with pytest.raises(ArithmeticError):
        a.orders(40,a.ZERO)
    with pytest.raises(ArithmeticError):
        a.anchor(60,a.ZERO,1)
    with pytest.raises(ArithmeticError):
        a.orbit(65,(a.ZERO,)*3)
