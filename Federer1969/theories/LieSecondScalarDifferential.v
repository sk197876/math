(** Federer (1969), 4.1.34, p. 394: a C2 scalar
    function supplies the original first-differential field
    and its actual symmetric second differential. Reuse
    3.1.11, including its recursive domains and proved
    symmetry.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormDifferentialLocal
  NormClassOneUP NormRegularity NormHigherDifferentialUP NormHigherDifferentialFirst
  NormSecondDifferential ContinuousMultilinearUP ContinuousMultilinearSealed
  ContinuousMultilinearOne ContinuousMultilinearNorm MultilinearSuccessorArguments
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section LieSecondScalarDifferential.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation abs:=(fun t:R^o=>`|t|).
Local Notation hAbs:=(@scalar_absolute_value_norm R).
Local Notation Z:=(fun k=>@ContinuousMultilinear.space R k X R^o NX abs hNX hAbs).
Local Notation ev:=(fun k=>@ContinuousMultilinear.evaluation R k X R^o NX abs hNX hAbs).
Local Notation ZN:=(fun k=>@ContinuousMultilinear.norm R k X R^o NX abs hNX hAbs).
Local Notation hZ:=(fun k=>@ContinuousMultilinear.laws R k X R^o NX abs hNX hAbs).
Local Notation op:=(@continuous_multilinear_one_operator R X R^o (Z 1%N)
  NX abs (ev 1%N) (ZN 1%N) (hZ 1%N)).
Variable U:set X.
Variable g:X->R^o.

(** Source for [lie_second_scalar_differential_model]: the
    second-derivative term in the first display after the
    Lie definition, Federer 4.1.34, p. 394. Every
    witness is an actual original differential. Class two
    supplies all witnesses; symmetry is a conclusion. *)
Theorem lie_second_scalar_differential_model:
  norm_class hNX hAbs U g 2%N->forall x,U x->
  exists F:X->Z 1%N,exists M:Hom X (Z 1%N),exists z:Z 2%N,
    (forall y,U y->has_norm_differential NX abs U g y (op (F y))) /\
    has_norm_differential NX (ZN 1%N) U F x M /\
    has_norm_higher_differential NX ev ZN U g 2%N x z /\
    (forall u v,op (M v) u=ev 2%N
      (multilinear_successor_arguments [ffun _:'I_1=>u] v) z) /\
    (forall u v,op (M v) u=op (M u) v).
Proof.
move=>hg x hx.
have hg1:=@norm_class_lower R X R^o NX abs hNX hAbs U g 2%N 1%N
  (leqnSn 1%N) hg.
have [_ [F [hF _]]]:=hg1.
have [_ [F2 [hF2 _]]]:=hg.
pose z:=F2 x.
have hSecond:=hF2 x hx.
have [G [hG [M [hM hLink]]]]:=hSecond.
have hUB:forall y,U y->exists w,has_norm_higher_differential NX ev ZN U g 1%N y w.
  move=>y hy;exists (F y);exact:hF y hy.
have hRestrict:=@norm_differential_restrict R X (Z 1%N) NX (ZN 1%N)
  (fun y=>exists w,has_norm_higher_differential NX ev ZN U g 1%N y w)
  U G x M hUB (hg.1 x hx).1 hM.
have hActual:has_norm_differential NX (ZN 1%N) U F x M.
  apply:(@norm_differential_domain_agreement R X (Z 1%N) NX (ZN 1%N)
    hNX U G F x M _ hRestrict)=>y hy.
  exact:hG y (F y) (hF y hy).
exists F,M,z;split.
- move=>y hy;exact:(@norm_higher_differential_first R X R^o NX abs hNX hAbs
    Z ev ZN hZ U g y (F y)).1 (hF y hy).
split;first exact:hActual.
split;first exact:hSecond.
split.
- move=>u v;change (ev 1%N [ffun _:'I_1=>u] (M v)=
    ev 2%N (multilinear_successor_arguments [ffun _:'I_1=>u] v) z).
  exact:hLink.
- move=>u v.
  change (ev 1%N [ffun _:'I_1=>u] (M v)=ev 1%N [ffun _:'I_1=>v] (M u)).
  rewrite !hLink.
  exact:(@norm_second_differential_symmetric R X R^o NX abs hNX hAbs
    Z ev ZN hZ U g x z hSecond u v).
Qed.
End LieSecondScalarDifferential.
