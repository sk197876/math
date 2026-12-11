(** Giusti (2003), section 8.5 and Theorem 10.3. A compactly
    supported scalar function after a coordinate change represents
    a test in the distributional weak derivative identity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  Hom NormDifferentialUP NormRegularity Distributions SmoothCompactSet
  SmoothFunctionSpaceUP SmoothFunctionSupport SmoothTestSubspaces SmoothTestSpaces SmoothTestEvaluation
  ModuleQuotient LinearSubspaceRepresentationUP EuclideanDistributionMeasureContext.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryScalarTestRealization.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).

Theorem giusti_10_3_scalar_test_representation (f : X -> R^o) (K : set T) :
  norm_class_all_orders GX GS U f -> compact K -> K `<=` U ->
  (forall x, ~ K x -> f x=0) -> exists theta : DT, tv theta = f.
Proof.
move=> hSmooth hK hKU hOff.
have hKT := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact XT ((fun x : X => (x : XT)) @` K)) in hKT.
rewrite image_id in hKT.
pose K0 := @Build_smooth_compact_set R X NX GX U K hKU hKT.
have [g hg] := smooth_function_evaluation_surjective hE hSmooth.
have hZero x (hx : ~ K x) : ev g x=0.
  case: (pselect (U x))=> hX0.
  - by rewrite (@hg x hX0) hOff.
  exact: (@smooth_function_evaluation_outside R X R^o NX NS GX GS U E ev hE g x hX0).
have hSupp := (@smooth_function_compact_support_iff R X R^o NX NS GX GS U E ev hE K0 g).2 hZero.
have hMem : smooth_compact_support_subspace hE g by exists K0.
have [theta hTheta] := subspace_representation_full (smooth_test_space_laws hE) hMem.
exists theta; apply: funext=> x.
change (ev (smooth_test_inclusion hE theta) x=f x).
rewrite hTheta.
case: (pselect (U x))=> hx; first exact: (@hg x hx).
have hxK : ~ K x by move=> hxK; exact: hx (@hKU x hxK).
by rewrite hZero // hOff.
Qed.
End BoundaryScalarTestRealization.
