(** MK2, Corollary 4.8. Smooth a class-one field with compact
    support inside the open domain. The smooth tests have one common
    compact support and their actual differentials converge uniformly. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormClassOneUP NormClassOneActualField NormDifferentialUP SmoothCompactSet
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomInner
  EuclideanHomInnerCharts CurrentMapDifferential EllipticSystemForms EllipticClassOneTestApproximation.
From Allard Require Import AllardFirstVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightClassOneTestApproximation.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (real_norm_metric_space NX).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation Der := (@current_map_differential R n n).
Local Notation Test := (@is_first_variation_test_field R n).

Lemma mk2_height_class_one_test_approximation (G : set X) (g : X -> X)
    (Dg : X -> H) (K : smooth_compact_set NX G) :
  open (G : set E) -> is_norm_class_one_field N N G g Dg ->
  (forall x, ~ smooth_compact_carrier K x -> g x=0) ->
  exists (C : smooth_compact_set NX G) (f : nat -> X -> X) (Df : nat -> X -> H),
    smooth_compact_carrier K `<=` smooth_compact_carrier C /\
    (forall i, Test G (f i) (Df i)) /\
    (forall i x, ~ smooth_compact_carrier C x -> f i x=0) /\
    (forall eps : R, 0<eps -> exists j, forall i, (j<=i)%N ->
      forall x, smooth_compact_carrier C x -> ON (Df i x-Dg x)<eps).
Proof.
move=> hOpen hClass hOff.
have hg : norm_class NX NX G g 1%N := (norm_class_firstP NX NX G g).2 (ex_intro _ Dg hClass).
have [C [f [hKC [hF [hFC hLim]]]]] := @elliptic_class_one_test_approximation R n n G g K hg hOff.
pose Df i := Der G (f i).
have hDg x (hx : G x) : Der G g x = Dg x :=
  current_map_differential_unique (norm_class_one_differential hClass hx).
exists C,f,Df; split=> //; split; last split=> //.
- move=> i; have [hS _] := hF i.
  split=> //.
  + apply: (@norm_class_one_actual_field R X X N N NX NX G (f i) (Df i)).
    * exact: (norm_class_firstP NX NX G (f i)).1 (hS 1%N).
    * by move=> x hx; exact: current_map_differential_actual.
  + have hCompact := smooth_compact_is_compact C.
    have hClosed := compact_closed (@metric_hausdorff R E) hCompact.
    have hSub : @closure E [set x : E | f i x <> 0] `<=` smooth_compact_carrier C.
      rewrite [X in _ `<=` X]((closure_id (smooth_compact_carrier C : set E)).1 hClosed).
      apply: closureS=> x hx; apply: contrapT=> hOut; apply: hx; exact: hFC i x hOut.
    have he : [set x : E | first_variation_support G (f i) x] = @closure E [set x : E | f i x <> 0].
      apply/seteqP; split=> x; first by case.
      move=> hx; exact: conj (smooth_compact_in_domain C x (hSub x hx)) hx.
    rewrite he.
    exact (@subclosed_compact E _ _ (@closed_closure E _) hCompact hSub).
- move=> eps hE.
  have [j hj] := hLim eps hE.
  exists j=> i hi x hx.
  have h := (hj i hi x hx).2.
  rewrite (hDg x (smooth_compact_in_domain C x hx)) in h.
  pose A := Df i x-Dg x.
  have he : inner_norm (@euclidean_hom_inner_productP R n n) A =
      hom_norm hP hP (@coordinate_basisP R n) A.
    apply: inner_norm_value; first exact: inner_norm_nonnegative.
    exact: inner_norm_sqr.
  change (is_true (inner_norm (@euclidean_hom_inner_productP R n n) A < eps)) in h.
  rewrite he in h.
  exact: le_lt_trans (hom_operator_norm_comparison hP hP (@coordinate_basisP R n) A).1 h.
Qed.
End HeightClassOneTestApproximation.
