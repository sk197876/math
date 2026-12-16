(** OpenAI (2026), Lemma 2.10. Cancellation of the two mixed
    terms for a localised Gaussian. *)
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
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace HorizontalFrame HorizontalChart HorizontalContraction GaussianCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section HeightGaussianFlux.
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

(** Source for [aer_gaussian_radial_factor]: blueprint eq:lt:height-gaussian.
    The displacement field contains one power of the radius. *)
Lemma aer_gaussian_radial_factor : field y = (gg y*s) *: u y.
Proof.
rewrite /aer_cutoff_field /aer_gaussian_field /aer_local_gaussian /aer_gaussian_direction.
by rewrite !scalerA mulfK ?(gt_eqF sp).
Qed.

(** Source for [aer_height_gaussian_flux]: blueprint eq:lt:height-gaussian.
    The map R0 represents the mixed block of the projection. The
    vector b is the gradient of the cut-off at the base point. *)
Theorem aer_height_gaussian_flux :
  D (R0 (field y)) + s^+2*BZ v (R0 basegrad) = s^+2*G0 y*BZ v (R0 b).
Proof.
rewrite aer_gaussian_radial_factor gradient (linB (hom_linear R0))
  !(linZ (hom_linear R0)) (bilBr (inner_bilinear hZ)) !(inner_scaler hZ).
have scale (a c w t : R) :
    a*s*w + s^+2*(c*t-a/s*w) = s^+2*c*t by field; rewrite gt_eqF.
exact (scale _ _ _ _).
Qed.

(** Source for [aer_height_gaussian_flux_tail]: blueprint eq:lt:chart-tail
    applied to the second of the two first variation tests. *)
Lemma aer_height_gaussian_flux_tail :
  (forall w, NZ (R0 w) <= NT w) -> NT b <= eta y ->
  `|s^+2*G0 y*BZ v (R0 b)| <= s^+2*NZ v*tail y.
Proof.
move=> contraction bound.
have gp := ltW (aer_gaussian_positive x m sp y).
rewrite normrM (ger0_norm (mulr_ge0 (sqr_ge0 s) gp)).
have le := le_trans (inner_cauchy hZ v _)
  (ler_wpM2l (inner_norm_nonnegative hZ v) (le_trans (contraction _) bound)).
apply: (le_trans (ler_wpM2l (mulr_ge0 (sqr_ge0 s) gp) le)).
rewrite /aer_gaussian_weight /aer_local_gaussian.
have eqn (t a c w : R) : t*a*(c*w) = t*c*(w*a) by ring.
rewrite (eqn (s^+2) (G0 y) (NZ v) (eta y)).
apply: (ler_wpM2l (mulr_ge0 (sqr_ge0 s) (inner_norm_nonnegative hZ v))).
apply: (ler_peMr (mulr_ge0 (aer_cutoff_positive cut y) gp)).
by rewrite lerDl sqr_ge0.
Qed.
End HeightGaussianFlux.
