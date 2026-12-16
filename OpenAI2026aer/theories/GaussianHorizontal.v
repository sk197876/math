(** OpenAI (2026), Lemma 2.9. Pointwise estimates for the lift
    of the localised Gaussian field in the horizontal frame. *)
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

Section GaussianHorizontal.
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
Variables (l d : R) (M : J).
Local Notation lift := (aer_horizontal_transport E F).
Hypothesis metric : aer_horizontal_chart Q E l d M.
Variables (x : Y) (s : R) (K : set Y) (h : R) (f eta : Y -> R)
  (df : T -> Hom T R^o).
Hypotheses (sp : 0 < s) (s1 : s <= 1) (cut : aer_chart_cutoff x K h f eta df).
Local Notation gg := (aer_local_gaussian x s f).
Local Notation rate := (aer_local_rate x s f).
Local Notation u := (aer_gaussian_direction x s).
Local Notation field := (aer_cutoff_field x s f).
Local Notation W := (aer_gaussian_weight x s f).
Local Notation tail := (aer_gaussian_weight x s eta).

(** Source for [aer_gaussian_horizontal]: blueprint lt:gaussian.
    The coordinate derivative of the lifted field is given by the
    product rule. The bound for the part with a derivative of f
    uses the weight with eta. *)
Theorem aer_gaussian_horizontal (y : Y) (L : Hom T T) (Z : H) (DM : Hom T J) :
  has_norm_differential NT NT setT field y L ->
  (forall v w, N (DM v w) <= d * l * NT v * NT w) ->
  (forall v, Z (M v) = DM v (field y) + M (L v)) ->
  let r := 6*d*W y + 4*tail y in
  [ /\ N (M (field y)) <= 2 * l*W y,
    ON (aer_tangent_block Q Z) <= W y + r,
    `|IP Z (P Q) + rate y| <= n%:R * r &
    forall S : G,
      `|IP (aer_tilt_operator Q S) (aer_tangent_block Q Z) -
        gg y * (aer_tilt Q S - aer_radial_defect S (E (u y)))| <=
          r * aer_tilt Q S ].
Proof.
move=> dl second rule r.
have [D [form trace size remainder]] := aer_cutoff_differential_split sp cut s1 dl.
have tn : 0 <= tail y := @aer_gaussian_weight_nonnegative R m x s sp eta y
  (aer_cutoff_positive cut y).
have length := aer_cutoff_field_size sp cut s1 y.
have op := aer_horizontal_product frame metric second rule length size tn remainder.
split.
- exact (le_trans (aer_horizontal_upper metric (field y))
    (ler_wpM2l (mulr_ge0 (ler0n R 2) (ltW (aer_horizontal_scale metric))) length)).
- exact (le_trans (aer_horizontal_size_error frame op) (lerD size (lexx _))).
- by have mass := aer_horizontal_divergence_error frame op; rewrite trace opprK in mass.
move=> S; have var := aer_horizontal_tilt_error op S.
by rewrite (aer_horizontal_gaussian_pairing frame S form) in var.
Qed.
End GaussianHorizontal.
