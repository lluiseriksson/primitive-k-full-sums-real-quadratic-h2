import RQ
open RQ

#eval [bits,shift,arch12,arch6,massLimit,feeSaving,yCost]
#eval ([(2,1,0),(3,1,1),(5,1,2),(11,1,3),(17,1,4),(19,1,4),(4,1,1),(7,1,2),(23,1,4),(13,1,3),
        (27,2,3),(4357,1000,2),(17256,10000,0),(1852,1000,0),(100,1,6),
        (62831852,10^7,2),(1000000,381966,1),(4,3,0),(9,8,0),(3,2,0)] :
      List (Nat × Nat × Nat)).map (fun (a,b,e) => [a,b,lo a b e,up a b e])
#eval (List.range 32).map (fun i => [rootUp (33+i) (33+i),rootUp (33+i) (32-i)])
#eval entries.map (fun x => [x.D,x.limit,x.last,x.reciprocal] ++
    [5,6,7,8].flatMap (fun k => [x.heightUp k,x.binaryUp k,num x k,den k]))
#eval entries.map (fun x => [x.D,sqrtLo x.D,unitFloor x.D,unitUp x.D])
#eval ([(2,2,436,0),(2,2,331,1),(6,4,1233,0),(6,4,1000,1),
        (10,8,2135,0),(10,8,1622,1),(12,10,2578,0),(12,10,1959,1),
        (14,12,3020,0),(14,12,2294,1),(16,14,3460,0),(16,14,2628,1),
        (7,5,1462,0),(9,7,1453,1),(4,2,750,0),(4,2,750,0)] :
      List (Nat × Nat × Nat × Nat)).map (fun (c,d,w,e) =>
  let a := d^2*(2*c-d)^2*1000^4
  let b := 384*w^4
  [a,b,lo a b e,up a b e])
