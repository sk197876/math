(** Federer (1969), 4.5.6, p. 479. Local Lebesgue convergence of
    characteristic blow-ups to a halfspace implies the two original
    zero-density conditions defining an exterior normal. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanAdditiveGroup EuclideanLebesgueDimensions
  MetricClosedBalls CurrentDilation MeasureUP MeasureBasic
  MetricDensityZeroPowerMass GaussGreenExteriorNormal
  GaussGreenBlowupPhaseTransport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenPhaseLimitNormal.
Variable R : realType.
Variable n : nat.
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hInner).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation P a u := (@gauss_green_exterior_halfspace R n a u).
Local Notation Q a u := (@gauss_green_interior_halfspace R n a u).
Variable (A : set X) (a u : X) (s : R).
Local Notation J r := (@current_dilation_map R n r @`
  (@euclidean_translation R n (-a) @` A)).
Local Notation B0 := (metric_closed_ball (0 : X) s).
Local Notation Ba b := (metric_closed_ball a b).
Local Notation sd U V := ((U `\` V) `|` (V `\` U)).

(** Source for [gauss_green_phase_limit_is_exterior_normal]:
    the local characteristic convergence in 4.5.6, p. 479, gives
    an actual normal in the sense of 4.5.5 without altering A on
    any exceptional set. *)
Theorem gauss_green_phase_limit_is_exterior_normal :
  0 < s -> inner_norm hInner u = 1 ->
  (forall e : R, 0 < e -> exists q : R, 0 < q /\ forall r : R,
    q < r -> (Leb (sd (J r) (Q 0 u) `&` B0) < e%:E)%E) ->
  @is_gauss_green_exterior_normal R n A a u.
Proof.
move=> hs hu hConv.
have hSmall e : 0 < e -> exists d : R, 0 < d /\ forall b : R,
    0 < b < d -> [ /\ (Leb ((P a u `&` A) `&` Ba b) <= (e * b^+n)%:E)%E &
                      (Leb ((Q a u `\` A) `&` Ba b) <= (e * b^+n)%:E)%E ].
  move=> he.
  have hE : 0 < e * s^+n := mulr_gt0 he (exprn_gt0 n hs).
  have [q [hq hTail]] := hConv _ hE.
  exists (s/q); split; first by rewrite divr_gt0.
  move=> b /andP [hb hB].
  pose r := s/b.
  have hr : 0 < r by rewrite /r divr_gt0.
  have hqr : q < r.
    rewrite /r (ltr_pdivlMr _ _ hb).
    by move: hB; rewrite (ltr_pdivlMr _ _ hq) mulrC.
  have eB : s/r = b.
    by rewrite /r invf_div mulrCA divff ?gt_eqF // mulr1.
  have er : r*b = s by rewrite /r -mulrA mulVf ?gt_eqF // mulr1.
  have [eOuter eInner] := @gauss_green_blowup_phase_errors R n a r hr A s u.
  rewrite eB in eOuter eInner.
  have hBound (D : set X) :
      ((r^+n)%:E * Leb D <= (e*s^+n)%:E)%E ->
      (Leb D <= (e*b^+n)%:E)%E.
    have hPos : (0 < (r^+n)%:E)%E by rewrite lte_fin exprn_gt0.
    have hFin : (r^+n)%:E \is a fin_num by rewrite fin_numE.
    move=> h; rewrite -(lee_pmul2l hFin hPos).
    rewrite -EFinM [r^+n * (e * b^+n)]mulrCA -exprMn er.
    exact h.
  split; apply: hBound; [rewrite -eOuter | rewrite -eInner].
  - apply: le_trans _ (ltW (hTail r hqr)).
    apply: (@measure_mono R X Leb hm).
    move=> x [[hx hxJ] hxB]; split; last exact hxB.
    left; split; first exact hxJ.
    move=> hn; have he' := lt_trans hx hn.
    by rewrite ltxx in he'.
  apply: le_trans _ (ltW (hTail r hqr)).
  by apply: (@measure_mono R X Leb hm)=> x [hx hxB]; split; [right|].
split; first exact hu.
split.
- have hPowers (e : R) (he : 0 < e) : exists d : R, 0 < d /\ forall b, 0 < b < d
  ->
      (Leb ((P a u `&` A) `&` Ba b) <= (e*b^+n)%:E)%E.
    have [d [hd hB]] := hSmall e he.
    by exists d; split=> // b hb; exact: (hB b hb).1.
  exact (@small_power_mass_metric_zero_density R [the metricType R of X] n Leb
    (P a u `&` A) a hm hPowers).
have hPowers (e : R) (he : 0 < e) : exists d : R, 0 < d /\ forall b, 0 < b < d
  ->
    (Leb ((Q a u `\` A) `&` Ba b) <= (e*b^+n)%:E)%E.
  have [d [hd hB]] := hSmall e he.
  by exists d; split=> // b hb; exact: (hB b hb).2.
exact (@small_power_mass_metric_zero_density R [the metricType R of X] n Leb (Q
  a u `\` A) a hm hPowers).
Qed.
End GaussGreenPhaseLimitNormal.
