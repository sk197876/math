(** OpenAI (2026), Lemma 2.10. The two first variations yield
    the Gaussian height formula up to a transition term. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace OrthonormalFamilies
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum LiftBlocks
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace HorizontalFrame HorizontalChart HorizontalContraction GaussianCutoff
  GaussianHorizontalTail HeightGaussianFlux HeightVectorBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section HeightGaussianPairing.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation J := (Hom T V).
Local Notation basis := (@coordinate_basisP R n).
Local Notation G := (projection_grassmann R n m).
Local Notation P Q := (set_val (Q : G) : H).
Local Notation IP := (hom_inner hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) T (Finite.clone 'I_m _)
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation Tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OT := (@euclidean_operator_norm R m m).
Variables (Q : G) (E : J) (F : Hom V T).
Hypothesis frame : aer_horizontal_frame Q E F.
Local Notation lift := (aer_horizontal_transport E F).
Variables (x : Y) (s : R) (K : set Y) (h : R) (f eta : Y -> R)
  (df : T -> Hom T R^o).
Hypotheses (sp : 0 < s) (s1 : s <= 1) (cut : aer_chart_cutoff x K h f eta df).
Local Notation gg := (aer_local_gaussian x s f).
Local Notation rate := (aer_local_rate x s f).
Local Notation u := (aer_gaussian_direction x s).
Local Notation field := (aer_cutoff_field x s f).
Local Notation W := (aer_gaussian_weight x s f).
Local Notation tail := (aer_gaussian_weight x s eta).
Variable j : nat.
Local Notation Z0 := (R_n R j).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation BZ := (@euclidean_inner_product R j).
Local Notation NZ := (inner_norm hZ).
Local Notation G0 := (@aer_gaussian R Y x s m).
Variables (y b : T) (D : Hom Z0 R^o) (v : Z0).
Hypothesis gradient : forall w, D w = BZ v w.
Local Notation basegrad := (G0 y *: b - (gg y/s) *: u y).
Variable R0 : Hom T Z0.
Variables (S : G) (A : Hom T T) (value hess : R).
Local Notation L := (aer_tilt_operator Q S).
Local Notation tilt := (aer_tilt Q S).
Local Notation radial := (aer_radial_defect S (E (u y))).
Local Notation stress := (tr A - IP L (lift A)).
Local Notation horiz := (value*stress + D (R0 (field y))).
Local Notation normal := (gg y*hess + BZ v (R0 basegrad)).
Local Notation main := (gg y*value*(radial-tilt) + s^+2*gg y*hess).
Local Notation budget := ((m%:R+tilt) * `|value| + s^+2*NZ v).

(** Source for [aer_height_gaussian_balance]: blueprint
    eq:lt:height-gaussian. Add the horizontal trace and the
    normal trace times the square of the radius to the rate. *)
Lemma aer_height_gaussian_balance :
  rate y*value + (horiz+s^+2*normal) - main =
    value*(stress-(-rate y - gg y*(tilt-radial))) + s^+2*G0 y*BZ v (R0 b).
Proof.
rewrite -(aer_height_gaussian_flux x f sp y b gradient R0).
have step (r t r0 w k q z a n0 g : R) :
    r*t + (t*r0+w+k*(q*z+a)) - (q*t*(n0-g)+k*q*z) =
    t*(r0-(-r-q*(g-n0)))+(w+k*a) by ring.
exact (step _ _ _ _ _ _ _ _ _ _).
Qed.

(** Source for [aer_height_gaussian_pairing]: blueprint
    eq:lt:height-gaussian and eq:lt:chart-tail. No estimates
    on the derivative of the height gradient enter the tail. *)
Theorem aer_height_gaussian_pairing :
  has_norm_differential NT NT setT field y A ->
  (forall w, NZ (R0 w) <= NT w) -> NT b <= eta y ->
  `|rate y*value + (horiz+s^+2*normal) - main| <= budget * tail y.
Proof.
move=> da contraction bound.
rewrite aer_height_gaussian_balance.
apply: (le_trans (ler_normD _ _)).
rewrite [leRHS]mulrDl normrM.
apply: lerD; last exact (aer_height_gaussian_flux_tail sp cut v contraction bound).
rewrite [(m%:R+tilt) * `|value|]mulrC -[leRHS]mulrA.
exact (ler_wpM2l (normr_ge0 _) (aer_gaussian_horizontal_tail frame sp s1 cut S da)).
Qed.
End HeightGaussianPairing.
