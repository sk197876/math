(** Federer (1969), 4.5.5–6, pp. 478–479. The characteristic
    error on a fixed ball around the rescaled origin is the original
    phase error on the corresponding shrinking ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric Bilinear EuclideanAdditiveGroup
  EuclideanLebesgueDimensions
  EuclideanLebesgueTranslation AffineDilation ProjectedVolumeDilation
  EuclideanNormClosedBalls MetricClosedBalls CurrentDilation MeasurePushforward
  GaussGreenDilationConeDensity GaussGreenExteriorNormal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenBlowupPhaseTransport.
Variable R : realType.
Variable n : nat.
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hInner).
Local Notation NX := (inner_norm hInner).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation P a u := (@gauss_green_exterior_halfspace R n a u).
Local Notation Q a u := (@gauss_green_interior_halfspace R n a u).
Variable a : X.
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation tau := (@euclidean_translation R n (-a)).
Local Notation dil := (@current_dilation_map R n r).
Local Notation f := (fun x : X => dil (tau x)).
Local Notation g := (fun y : X => a + r^-1 *: y).

(** Source for [gauss_green_blowup_phase_cancel_left]:
    The inverse affine rescaling recovers the original point
    when transporting the phase error of Federer 4.5.5, p. 478. *)
Local Lemma gauss_green_blowup_phase_cancel_left : cancel f g.
Proof.
move=> x; rewrite current_dilation_mapE scalerA mulVf ?gt_eqF // scale1r.
by rewrite /euclidean_translation addrA subrr add0r.
Qed.

(** Source for [gauss_green_blowup_phase_cancel_right]:
    The affine rescaling of the inverse image recovers the
    testing point in the phase limit of Federer 4.5.5, p. 478. *)
Local Lemma gauss_green_blowup_phase_cancel_right : cancel g f.
Proof.
move=> y; rewrite current_dilation_mapE /euclidean_translation addrA addNr
  add0r.
by rewrite scalerA mulfV ?gt_eqF // scale1r.
Qed.

(** Source for [gauss_green_blowup_phase_volume]: rescaling any
    phase error multiplies its Euclidean measure by the nth power,
    as in Federer 4.5.5, p. 478, from 2.7.16. *)
Lemma gauss_green_blowup_phase_volume (D : set X) :
  Leb (dil @` (tau @` D)) = ((r ^+ n)%:E * Leb D)%E.
Proof.
have eMap : dil = @affine_dilation R (R_n R n) 0 r.
  apply: funext=> x.
  by rewrite current_dilation_mapE /affine_dilation scaler0 add0r.
rewrite eMap euclidean_affine_dilation_volume (ger0_norm (ltW hr)).
by rewrite euclidean_lebesgue_translation.
Qed.

(** Source for [gauss_green_blowup_phase_errors]: the two original
    directional errors in 4.5.5, p. 477, are the strict relative
    phase errors of the rescaled measurable set on the fixed ball. *)
Lemma gauss_green_blowup_phase_errors (A : set X) (s : R) (u : X) :
  let J := dil @` (tau @` A) in
  let B0 := metric_closed_ball (0 : X) s in
  let Ba := metric_closed_ball a (s/r) in
  [ /\ (Leb ((P 0 u `&` J) `&` B0) =
      ((r ^+ n)%:E * Leb ((P a u `&` A) `&` Ba))%E) &
    (Leb ((Q 0 u `\` J) `&` B0) =
      ((r ^+ n)%:E * Leb ((Q a u `\` A) `&` Ba))%E) ].
Proof.
move=> J B0 Ba.
have hF := gauss_green_blowup_phase_cancel_left.
have hG := gauss_green_blowup_phase_cancel_right.
have e (x : X) : f x = r *: (x-a).
  by rewrite current_dilation_mapE /euclidean_translation addrC.
have hB x : B0 (f x) <-> Ba x.
  rewrite /B0 /Ba /metric_closed_ball /= !inner_metric_distanceE e sub0r
    inner_normN
    inner_normZ (ger0_norm (ltW hr)) -[a-x]opprB inner_normN.
  by rewrite (ler_pdivlMr _ _ hr) [r * _]mulrC.
have hP x : P 0 u (f x) <-> P a u x.
  by rewrite /gauss_green_exterior_halfspace /= subr0 e
    (bilZl (@euclidean_inner_bilinear R n)) (pmulr_rgt0 _ hr).
have hQ x : Q 0 u (f x) <-> Q a u x.
  by rewrite /gauss_green_interior_halfspace /= subr0 e
    (bilZl (@euclidean_inner_bilinear R n)) (pmulr_rlt0 _ hr).
have hImage (D : set X) x : (dil @` (tau @` D)) (f x) <-> D x.
  split; last by move=> hx; exists (tau x); [by exists x|].
  move=> [y [z hz <-] hz']; have h := can_inj hF hz'.
  by rewrite -h.
have eLeft : ((P 0 u `&` J) `&` B0) = dil @` (tau @` ((P a u `&` A) `&` Ba)).
  apply/seteqP; split=> y; rewrite -[y](hG y).
  - move=> [[hyP hyA] hyB]; apply: (hImage _ _).2.
    exact: conj (conj ((hP _).1 hyP) ((hImage _ _).1 hyA)) ((hB _).1 hyB).
  move=> /((hImage _ _).1) [[hyP hyA] hyB].
  exact: conj (conj ((hP _).2 hyP) ((hImage _ _).2 hyA)) ((hB _).2 hyB).
have eRight : ((Q 0 u `\` J) `&` B0) = dil @` (tau @` ((Q a u `\` A) `&` Ba)).
  apply/seteqP; split=> y; rewrite -[y](hG y).
  - move=> [[hyQ hyA] hyB]; apply: (hImage _ _).2.
    split; last exact: (hB _).1 hyB.
    split; first exact: (hQ _).1 hyQ.
    by move=> hy; apply: hyA; exact: (hImage _ _).2 hy.
  move=> /((hImage _ _).1) [[hyQ hyA] hyB].
  split; last exact: (hB _).2 hyB.
  split; first exact: (hQ _).2 hyQ.
  by move=> hy; apply: hyA; exact: (hImage _ _).1 hy.
by rewrite eLeft eRight !gauss_green_blowup_phase_volume.
Qed.
End GaussGreenBlowupPhaseTransport.
