(** MK2, Corollary 4.8. The cutoff times normal displacement
    is class one, with support inside the support of the cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormRegularityOperations NormRegularityBilinear NormClassOneUP
  NormBoundedLinearTopology NormDifferentialUP CompactSupportFunctionUP SmoothCompactSet.
From MK2 Require Import HeightNearestClass HeightTube.
From MK2 Require Import HeightCurvatureBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightTestClassOne.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation NR := (@scalar_absolute_value_norm R).
Local Notation E := (real_norm_metric_space NX).
Local Notation U := (@mk2_height_tube R n m).
Local Notation alpha := (@mk2_height_normal_displacement R n).

Lemma mk2_height_test_class_one (M G : set X) (phi : X -> R) :
  @mk2_4_1_height_setup R n m M -> open (G : set E) -> G `<=` U M ->
  norm_class_all_orders NX NR G phi ->
  compact (@real_function_support R E phi) -> @real_function_support R E phi `<=` G ->
  let g := fun x=>phi x^+2*:alpha M x in
  exists (K : smooth_compact_set NX G) (Dg : X -> H),
    is_norm_class_one_field N N G g Dg /\
    (forall x, ~ smooth_compact_carrier K x -> g x=0).
Proof.
move=> hM hOpen hGU hPhi hComp hIn g.
have hUG := (@mk2_height_nearest_class_one R n m M hM).2.
have hInt x (hx : G x) : norm_domain_interior N G x :=
  (norm_domain_interior_neighbourhood NX G x).2 (open_nbhs_nbhs (conj hOpen hx)).
have hA : norm_class NX NX G (alpha M) 1%N := norm_class_open_restriction hGU hInt hUG.
have hP1 := hPhi 1%N.
have hP2 : norm_class NX NR G (fun x=>phi x^+2) 1%N.
  have he := @norm_class_scalar_product R X R^o N (fun t : R^o=>`|t|) NX NR G phi phi 1%N hP1 hP1.
  apply: (norm_class_domain_agreement _ he).
  by move=> x _; rewrite expr2.
have hG : norm_class NX NX G g 1%N := norm_class_scalar_product hP2 hA.
have [D hD] := (norm_class_firstP NX NX G g).1 hG.
pose K := @Build_smooth_compact_set R X N NX G (@real_function_support R E phi) hIn hComp.
exists K,D; split=> // x hx.
have hZ := real_function_zero_off_support hx.
by rewrite /g hZ expr0n // scale0r.
Qed.
End HeightTestClassOne.
