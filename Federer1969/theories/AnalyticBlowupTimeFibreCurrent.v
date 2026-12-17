(** Federer (1969), 4.3.18, p. 459. A current on a time fibre
    whose coefficient is the lifted spatial density is the
    actual inclusion image of the spatial current. The proof
    uses the Hausdorff measure identity on the fibre. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws NormRegularity
  RealMetricBackground ProperMapUP EuclideanOneCoordinate EuclideanBlockLinearMaps
  TopologicalBorel InnerOwnNormTopology CurrentEuclideanLinearSmooth CurrentCartesianPointInclusion
  CurrentCoefficientNorms CurrentSpaces CurrentEvaluation CurrentRectifiableSourceUP
  CurrentWholeProperPullbackTest CurrentProperSupport CurrentPushforwardSealed CurrentSplitMapProperSupport
  SmoothTestSpaces SmoothFormPullbackSealed SmoothFormPullbackUP
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP AlternatingDual AlternatingPairing PairingLinear
  ExteriorGrading ExteriorMaps MeasureUP
  MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  RestrictedIntegralIdentity RealSubsetIntegralGraph SummableRealFunctionUP
  PartialFunctionPrecomposition CovariantMeasureImage InjectivePushforwardIntegral
  AnalyticCurrentBlowupMaps AnalyticBlowupTimeRegularity AnalyticBlowupTimeFibreMeasure.
From Federer Require Import NormClassZeroTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupTimeFibreCurrent.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation IT i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation E i := (@current_smooth_space R h2 i (Full i) (hFull i) m).
Local Notation TV i := (@current_test_value R h2 i (Full i) (hFull i) m).
Local Notation EV i := (@current_smooth_value R h2 i (Full i) (hFull i) m).
Local Notation inc i := (smooth_test_inclusion (@current_smooth_space_laws R h2 i (Full i) (hFull i) m)).
Local Notation H i := (@hausdorff_measure R (IT i) m).
Local Notation act i := (@current_value R h2 i (Full i) (hFull i) m).
Local Notation p := (@analytic_blowup_time R n).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation e := (@euclidean_one_embed R).
Local Notation I := (@euclidean_last_injection_map R 1 n).
Variable t : R.
Local Notation J := (@analytic_blowup_pair R n t).
Local Notation L := [set w | p w=t].
Local Notation hJ := (@current_cartesian_point_inclusion_smooth R 1 n (Full n) (hFull n) (e t)).
Local Notation hq := (@current_euclidean_linear_smooth R d n q (Full d) (hFull d)).
Local Notation pb := (@SmoothFormPullback.operator R h2 n d m (Full n) (Full d) (hFull n) (hFull d)
  J (Range n) hJ).

Local Lemma blowup_time_fibre_closed : @closed (XT d) L.
Proof.
change (@closed (XT d) (p @^-1` [set t])).
have hPoint : @closed (real_line_metric R) [set t].
  exact: (compact_closed (@metric_hausdorff R (real_line_metric R))
    (@compact_set1 (real_line_metric R) t)).
exact ((@continuous_closedP (XT d) (real_line_metric R) p).1
  (@analytic_blowup_time_continuous R n) [set t] hPoint).
Qed.

(** Source for [analytic_blowup_time_fibre_inclusion_proper]:
    the affine inclusion of the time level in Federer
    4.3.18, p. 459, is proper by its continuous inverse q. *)
Lemma analytic_blowup_time_fibre_inclusion_proper : @is_proper_map (XT n) (XT d) J.
Proof.
move=> K hK.
have eK : J @^-1` K = q @` (K `&` L).
  apply/seteqP; split=> x.
  - move=> hx; exists (J x); last exact: analytic_blowup_pair_space.
    split; first exact hx.
    exact: analytic_blowup_pair_time.
  - move=> [w [hw ht] <-].
    by change (K (J (q w))); rewrite -ht analytic_blowup_pair_eta.
rewrite eK.
have hQC : continuous (q : XT d -> XT n).
  move=> w; exact: (@norm_class_zero_continuous_at R (X d) (X n) (N d) (N n)
    (hN d) (hN n) (Full d) q w (norm_class_continuous (hq 0%N)) Logic.I).
exact: (continuous_compact (continuous_subspaceT hQC) (compact_closedI hK blowup_time_fibre_closed)).
Qed.

Variable g : X n -> exterior_power (X n) m.
Local Definition time_fibre_density (w : X d) :=
  if pselect (L w) then exterior_power_map (hom_as_linear I) m (g (q w)) else 0.
Local Notation gL := time_fibre_density.
Variables (T : C n) (S : C d).
Hypothesis hT : @is_current_rectifiable_source R h2 n m (Full n) (hFull n) g T.
Hypothesis hS : @is_current_rectifiable_source R h2 d m (Full d) (hFull d) (fun w => gL w) S.

(** Source for [analytic_blowup_time_fibre_inclusion_current]:
    the current on the fixed time fibre in Federer 4.3.18,
    p. 459, is the inclusion image with the displayed
    spatial coefficient. *)
Theorem analytic_blowup_time_fibre_inclusion_current
    (hp : @is_current_proper_on_support R h2 n d m (Full n) (hFull n) (Full d) T J (Range n)) :
  @CurrentPushforward.value R h2 n d m (Full n) (Full d) (hFull n) (hFull d) T J (Range n) hJ hp = S.
Proof.
apply: current_values_extensional=> phi.
have [psi hPsi] := @current_whole_proper_pullback_test R h2 n d m J hJ phi
  analytic_blowup_time_fibre_inclusion_proper.
rewrite (@current_whole_pullback_action R h2 n d m J hJ T phi psi hp hPsi).
pose F w := pairing (gL w) (TV d phi w).
have hOff w : ~L w -> F w=0.
  move=> hn; rewrite /F /time_fibre_density; case: pselect=> hw; first by case: (hn hw).
  by rewrite -pairing_leftE linear0.
have hHd := @hausdorff_measure_is_measure R (IT d) m.
have hHn := @hausdorff_measure_is_measure R (IT n) m.
have hLM : measure_measurable (H d) L.
  apply: (borel_regular_borel_measurable hHd (@hausdorff_measure_borel_regular R (IT d) m)).
  apply: (inner_own_norm_borel_iff (@euclidean_inner_productP R d) _).2.
  exact: closed_borel_set blowup_time_fibre_closed.
have hSrc := (@real_subset_integral_total R (X d) (H d) L F F (act d S phi)%:E
  (fun _ _ => erefl _) hOff).2 (hS phi).
have hSrc' := (@restricted_integral_zero_extension_iff R (X d) (H d) hHd L
  (real_total_integrand F) (act d S phi)%:E hLM).2 hSrc.
rewrite -(@analytic_blowup_time_fibre_inclusion_measure R n t m) in hSrc'.
have hPre := (@injective_pushforward_integral_iff R (X n) (X d) (H n) hHn J (real_total_integrand F)
  (can_inj (@analytic_blowup_pair_space R n t)) (act d S phi)%:E).2 hSrc'.
have hEq x : F (J x) = pairing (g x) (TV n psi x).
  have hD := @current_cartesian_point_inclusion_differential R 1 n (Full n) (hFull n) (e t) x Logic.I.
  have hPull := @smooth_form_pullback_values R n d m (Full n) (Full d) (E d) (E n) (EV d) (EV n)
    J pb (@SmoothFormPullback.laws R h2 n d m (Full n) (Full d) (hFull n) (hFull d) J (Range n) hJ)
    (inc d phi) x I Logic.I hD.
  rewrite -hPsi in hPull.
  rewrite /F /time_fibre_density.
  case: (pselect (L (J x)))=> hx; last by exfalso; exact: hx (analytic_blowup_pair_time t x).
  have eQ : q (J x) = x := @analytic_blowup_pair_space R n t x.
  by rewrite eQ -A_m_dual_pairing -hPull.
have hInt : is_measure_integral (H n) (real_total_integrand (fun x => pairing (g x) (TV n psi x)))
    (act d S phi)%:E.
  apply: (measure_integral_graph_equivalent _ hPre)=> x z.
  rewrite precompose_total_integrand_graph !real_total_integrand_graph.
  change ((F (J x))%:E = z <-> (pairing (g x) (TV n psi x))%:E = z).
  by rewrite hEq.
exact: EFin_inj (measure_integral_unique (hT psi) hInt).
Qed.
End AnalyticBlowupTimeFibreCurrent.
