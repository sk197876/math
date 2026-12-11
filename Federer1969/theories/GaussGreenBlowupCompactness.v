(** Federer (1969), 4.5.6, p. 479. At a point of finite upper
    boundary density the rescaled characteristic sets have a
    subsequential characteristic limit in every fixed ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  EuclideanAdditiveGroup EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanNormClosedBalls EuclideanCharacteristicCurrent
  EuclideanCharacteristicRestriction
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion CurrentMassSealed
  CurrentAmbientVariation CurrentTranslations CurrentDilation NormalCurrentsUP
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityLocalReplacement
  IntegralClosureBall MetricDensities MeasureUP GaussGreenTranslatedVariation
  GaussGreenRescaledVariation GaussGreenCharacteristicBlowup
  GaussGreenCharacteristicBallCut GaussGreenCharacteristicCompactness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenBlowupCompactness.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation rep k := (@is_integration_representable_current R h2 n k F hF).
Local Notation Bd := (@current_boundary R h2 n j F hF).
Local Notation ambient T hT := (@current_ambient_variation R h2 n j T hT).
Local Notation M := (@CurrentMass.value R h2 n n F hF).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation char A hA := (@euclidean_characteristic_current R h2 n A hA).
Variable (A : set X) (hA : measure_measurable Leb A).
Hypothesis hT : @is_locally_normal_current R h2 n F hF n (char A hA).
Variable a : X.
Local Notation B t := ([set x : XT | @ball_distance R n 0 x <= t]).
Local Notation tau := (@euclidean_translation R n (-a)).
Local Notation dil r := (@current_dilation_map R n r).
Local Notation P r := (dil r @` (tau @` A)).
Local Notation hP r hr :=
  (@gauss_green_characteristic_blowup_measurable R j a r hr A hA).
Local Notation Cut r s := (P r `&` B s).
Local Notation hCut r s hr :=
  (@gauss_green_characteristic_ball_cut_measurable R j 0 s (P r) (hP r hr)).
Local Notation hBd := hT.2.

(** Source for [gauss_green_blowup_locally_normal]:
    Actual translation and positive dilation preserve local
    normality of the characteristic current before the fixed-ball
    cut in Federer 4.5.6, p. 479. *)
Local Lemma gauss_green_blowup_locally_normal r (hr : 0 < r) :
  @is_locally_normal_current R h2 n F hF n (char (P r) (hP r hr)).
Proof.
split; first exact: euclidean_characteristic_current_representable.
rewrite -(@gauss_green_characteristic_blowup R h2 j a r hr A hA)
  /has_representable_current_boundary gauss_green_blowup_boundary.
exact: (@federer_4_2_8_representable R h2 n j r hr _
  (@gauss_green_translated_representable R h2 n j (-a) _ hBd)).
Qed.

(** Source for [gauss_green_blowup_characteristic_compactness]: the
    mass-convergent subsequence of the actual cut top currents, by
    4.2.17 in the proof of 4.5.6, p. 479. The radius is arbitrary. *)
Theorem gauss_green_blowup_characteristic_compactness s (hs : 0 < s) :
  (@upper_metric_density R XT j (ambient (Bd (char A hA)) hBd) a < +oo)%E ->
  exists d : R, 0 < d /\ forall (r : nat -> R) (hr : forall i, 0 < r i),
    (forall i, d < r i) ->
    exists (k : nat -> nat) (G : set X) (hG : measure_measurable Leb G),
      [ /\ (forall i, (i <= k i)%N), G `<=` B s &
        forall e : R, 0 < e -> exists l, forall i, (l <= i)%N ->
          (M (char (Cut (r (k i)) s) (hCut (r (k i)) s (hr (k i))) -
            char G hG) < e%:E)%E ].
Proof.
move=> hD.
have [d [b [[hd hb] hUniform]]] :=
  @gauss_green_rescaled_variation_uniform R h2 n j a
    (Bd (char A hA)) hBd s hs hD.
exists d; split; first exact hd.
move=> r hr hR.
pose K := @closed_ball_index R n 0 s.
pose c := euclidean_unit_ball_volume R n * s ^+ n +
  (euclidean_unit_ball_volume R n * (n%:R : R) * (s+1)^+j + b).
have hc : 0 <= c.
  have ha := ltW (euclidean_unit_ball_volumeE R n).2.
  by rewrite /c !addr_ge0 ?mulr_ge0 ?ha ?exprn_ge0 ?addr_ge0 ?ler0n ?ler01 ?ltW.
have hN i := @gauss_green_blowup_locally_normal (r i) (hr i).
have hBound i : (ambient (Bd (char (P (r i)) (hP (r i) (hr i))))
    (hN i).2 (B s) <= b%:E)%E.
  pose S := Bd (char (P (r i)) (hP (r i) (hr i))).
  pose hS : rep j S := (hN i).2.
  pose Q := @current_dilation R h2 n j (r i) (hr i)
    (@current_translation_pushforward R h2 n j (-a) (Bd (char A hA))).
  have e : S = Q.
    rewrite /S /Q.
    rewrite -(@gauss_green_characteristic_blowup R h2 j a (r i) (hr i) A hA).
    exact: gauss_green_blowup_boundary.
  have hQ : rep j Q by rewrite -e.
  have hCongruent D (eD : S = D) (hRepD : rep j D) :
      ambient S hS (B s) = ambient D hRepD (B s).
    subst D; by rewrite (Prop_irrelevance hRepD hS).
  rewrite (hCongruent Q e hQ).
  have h := hUniform (r i) (hr i) (hR i) hQ.
  by rewrite euclidean_norm_closed_ballE in h.
have hCuts i := @gauss_green_characteristic_ball_cut_normal_mass R h2 j 0 s
  (P (r i)) (hP (r i) (hr i)) hs b (hN i) (hBound i).
have hRet := @integral_closure_ball_retract R n 0 s (ltW hs).
exact: (@gauss_green_characteristic_mass_compactness R h2 n K c
  (fun i => Cut (r i) s) (fun i => hCut (r i) s (hr i)) hRet hc
  (fun i x hx=> hx.2) hCuts).
Qed.
End GaussGreenBlowupCompactness.
