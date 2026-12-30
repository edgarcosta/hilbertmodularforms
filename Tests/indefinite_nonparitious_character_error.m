// The indefinite method does not support a nonparitious weight with a
// character of order > 2: it splits H^1 over a quadratic extension of the
// weight field, which does not contain Q(zeta_d). It used to fail deep in
// the computation ("Sequence mutation failed"); it must now say so.
// Over the cubic field of discriminant 49, a space of prime level of norm
// 181 with a character of order 4 in weight [2,2,3] uses this method.

R<x> := PolynomialRing(Rationals());
F := NumberField(x^3 - x^2 - 2*x + 1);
ZF := Integers(F);
found := false;
for P in [t[1] : t in Factorization(181*ZF)] do
  H := HeckeCharacterGroup(P, [1, 2, 3]);
  cs := [c : c in Elements(H) | Order(c) eq 4 and IsCompatibleWeight(c, [2, 2, 3])];
  if #cs gt 0 then
    M := HilbertCuspForms(F, P, cs[1], [2, 2, 3]);
    found := true;
    break;
  end if;
end for;
assert found;
try
  _ := Dimension(M);
  failed := false;
catch e
  failed := true;
  assert "does not support a nonparitious weight" in e`Object;
end try;
assert failed;
