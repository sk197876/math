(** Federer (1969), 4.3.10, p. 447: contraction over the
    ball centred at y for a translated map equals contraction
    over the ball centred at the inverse translate of y. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct EuclideanAdditiveGroup
  EuclideanLebesgueDimensions EuclideanLebesgueTranslation CurrentSpaces CurrentEvaluation FlatCurrentsUP
  LipschitzUP MetricLocalLipschitzComposition MetricClosedBalls
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureBijectionUP MeasureBijectionIntegralTransport
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  SummableRealFunctionUP PartialFunctionUP PartialFunctionPrecomposition
  MapSliceBallForm MapSliceDefinition MapSliceImage MapSliceCurrent SlicePropertiesIntegral
  SliceHolderContractionIntegral SliceHolderTranslation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderTranslatedBall.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Variable d : Y.
Local Notation tau := (@euclidean_translation R n d).
Local Notation taui := (@euclidean_translation R n (-d)).
Local Notation hTau := (@slice_holder_translation_local R n d).
Local Notation g := (fun x : X => tau (f x)).
Local Notation hg := (@metric_local_lipschitz_composition R XT YT YT U setT
  f tau (fun _ _ => Logic.I) hf hTau).
Local Notation C m := (@current_space R h2 N U hU m).
Local Notation Flat m := (@is_flat_current R h2 N m U hU).
Local Notation val := (@current_value R h2 N U hU k).
Local Notation Slice f hf T hT := (@map_slice R h2 N n k U hU f hf T hT).
Local Notation contract f hf T hT := (@map_slice_form_contraction R h2 N n k U hU f hf T hT).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation B y r := (@metric_closed_ball R [the metricType R of YT] y r).
Local Notation ball y r := (@map_slice_ball_form R h2 n y r).
Local Notation chi y r := (@slice_holder_ball_characteristic R n y r).

(** Source for [slice_holder_translated_ball_contraction]: the shift
    used in the first estimate in Federer 4.3.10, p. 447.
    Apply the translated slice and 4.3.2(1), pp. 438–439.
    Lebesgue measure is translation invariant by 2.7.16(1), p. 135. *)
Lemma slice_holder_translated_ball_contraction (T : C (k+n)) (hT : Flat (k+n) T)
    (y : Y) (r : R) :
  contract g hg T hT (ball y r) = contract f hf T hT (ball (taui y) r).
Proof.
apply: (@current_values_extensional R h2 N k U hU)=> psi.
pose A (z : YT) := chi (taui y) r z * val (Slice f hf T hT z) psi.
pose B' (z : YT) := chi y r z * val (Slice g hg T hT z) psi.
have hF := @federer_4_3_2_1 R h2 N n k U hU f hf T hT (chi (taui y) r) psi
  (@slice_holder_ball_characteristic_baire R n (taui y) r).
have hG := @federer_4_3_2_1 R h2 N n k U hU g hg T hT (chi y r) psi
  (@slice_holder_ball_characteristic_baire R n y r).
rewrite (@slice_holder_ball_characteristic_volume R n h2 (taui y) r) in hF.
rewrite (@slice_holder_ball_characteristic_volume R n h2 y r) in hG.
have hBij : is_measure_bijection Leb Leb taui tau.
  constructor.
  - have hInv := @euclidean_translationK R n (-d).
    by rewrite opprK in hInv.
  - exact: euclidean_translationK.
  - exact: (@euclidean_lebesgue_translation_pushforward R n (-d)).
have hS := (@measure_bijection_integral_iff R YT YT Leb Leb hLeb taui tau hBij
  (real_total_integrand A) _).2 hF.
have hS' : is_measure_integral Leb (real_total_integrand (fun z : YT => A (taui z)))
    (val (contract f hf T hT (ball (taui y) r)) psi)%:E.
  apply: (measure_integral_graph_equivalent _ hS)=> z b.
  exact: iff_refl.
have hChi z : chi (taui y) r (taui z) = chi y r z.
  have he : B (taui y) r (taui z) <-> B y r z.
    change (is_true (mdist (taui y : YT) (taui z : YT) <= r) <-> is_true (mdist (y : YT) z <= r)).
    by rewrite slice_holder_translation_distance.
  rewrite /slice_holder_ball_characteristic.
  case: pselect=> hz; case: pselect=> hzr => //.
  - exfalso; exact: hzr (he.1 hz).
  - exfalso; exact: hz (he.2 hzr).
have hAE := @slice_holder_translated_slice R h2 N n k U hU f hf d T hT.
have hSame : measure_almost_everywhere Leb [set z | A (taui z) = B' z].
  apply: (measure_almost_everywhere_mono hLeb _ hAE)=> z hz.
  change (Slice g hg T hT z = Slice f hf T hT (z-d)) in hz.
  change (A (taui z) = B' z).
  have hArg : taui z = z-d by rewrite /taui /euclidean_translation addrC.
  by rewrite /A /B' hChi hz hArg.
have hB := slice_real_total_almost_integral hLeb hSame hS'.
apply: EFin_inj.
exact (measure_integral_unique hG hB).
Qed.
End SliceHolderTranslatedBall.
