(** Giusti (2003), Proposition 10.1 and Theorem 10.3, pp. 350–353.
    The compact cutoff support supplies a common step margin in
    the tangential directions for both points of each tested quotient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  EuclideanHomInnerCharts InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness
  NormDifferentialUP NormHigherCurveDerivativeUP LocalUniquenessExample CompactNormDomainRadius DifferenceQuotientBasics
  EuclideanDistributionMeasureContext.
From Giusti2003 Require Import BoundaryPrincipalEnergy.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryPatchStepSupport.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Variables (K A : set E).
Hypotheses (hK : compact K) (hKA : K `<=` A)
  (hA : forall x, A x -> norm_domain_interior NX A x).
Variable zeta : X -> R^o.
Variable J : X -> Hom X R^o.
Hypothesis hOff : forall x, ~ K x -> zeta x = 0 /\ J x = 0.
Variable u : X -> Y.
Variable Du : X -> H.
Local Notation Q e t f := (difference_quotient_dir f e t).
Local Notation Z e t := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (Q e t u x)) (J x)).
Local Notation W e t := (@giusti_10_1_cutoff_gradient R E H zeta (Q e t Du) (Z e t)).
Local Notation V e t := (@giusti_10_1_squared_cutoff_gradient R E H zeta (Q e t Du) (Z e t)).

Theorem giusti_10_3_patch_step_support :
  exists d : R, 0 < d /\ forall (e : X) (t : R), NX e <= 1 -> `|t| < d ->
    (forall x, ~ K x -> Z e t x = 0 /\ W e t x = 0 /\ V e t x = 0) /\
    (forall x, V e t x <> 0 -> A x /\ A (x+t*:e)).
Proof.
have hKT := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact XT ((fun x : X => x) @` K)) in hKT.
rewrite image_id in hKT.
have [d [hd hMargin]] := @norm_compact_uniform_domain_radius R X NX GX A K hKT
  (fun x hx => @hA x (@hKA x hx)).
exists d; split=> // e t he ht.
have hZ x (hx : ~ K x) : Z e t x = 0.
  apply: hom_ext=> y.
  rewrite (@hOff x hx).2 hom_compE !hom_zeroE /scalar_coefficient_linear_map /=.
  by rewrite scale0r.
have hZero x (hx : ~ K x) : Z e t x = 0 /\ W e t x = 0 /\ V e t x = 0.
  by rewrite /giusti_10_1_cutoff_gradient /giusti_10_1_squared_cutoff_gradient
    (hZ x hx) (@hOff x hx).1 expr0n // mulr0 !scale0r !add0r.
split; first exact: hZero.
move=> x hx.
have hxK : K x.
  case: (pselect (K x))=> // hOut.
  by case: hx; exact: (hZero x hOut).2.2.
split; first exact: @hKA x hxK.
apply: (@hMargin x (t*:e) hxK).
rewrite inner_normZ.
apply: le_lt_trans _ ht.
have h := @ler_wpM2l R _ (normr_ge0 (t : R)) _ _ he.
by rewrite mulr1 in h.
Qed.
End BoundaryPatchStepSupport.
