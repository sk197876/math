(** MK2, Lemma 7.6. Bound the mean gradient on the half ball
    by the original Dirichlet energy. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric InnerNormedTopology
  HilbertFormCompactness RealNormUP FiniteCoordinates EuclideanBallVolume
  EuclideanCoordinateMetric EuclideanLebesgueHaar RegularityHomColumns
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  RealPower RealPowerContinuity.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import AreaFiniteMassNorms AreaHessianRadiusScaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HalfBallMeanGradient.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B s := [set x : T | NX (x-(0:T)) < s].
Local Notation mu s := (measure_restrict Leb (B s)).
Local Notation hm s := (measure_restrict_is_measure hLeb (B s)).
Local Notation L s := (total_scalar_lp (mu s) (2:R)%:E).
Local Notation N s := (finite_total_scalar_lp_norm (mu s) (2:R)%:E).
Local Notation e := (@coordinate_basis R m).
Local Notation I s f b := (is_measure_integral (mu s) (real_total_integrand f) b%:E).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation mass s := (omega*s^+m).
Local Notation J := [the finType of ('I_m * 'I_k)%type].
Local Notation Grad F := (fun x : T => NH (F x)).
Local Notation A F i j := (fun x : T => F x (e i) j).

Theorem mk2_7_6_half_ball_mean_gradient_bound (r : R) (F Fg : X -> H) (b : H) :
  0 < r -> L r (Grad F) -> L r (Grad Fg) ->
  (forall i j, L (r/2) (A F i j) /\ I (r/2) (A F i j) (b (e i) j*mass (r/2))) ->
  N r (Grad F) <= 4*N r (Grad Fg) ->
  NH b <= (4*#|J|%:R/(Num.sqrt (omega*(1/2)^+m))) *
    real_power r (-(m%:R/2))*N r (Grad Fg).
Proof.
move=> hr hF hG hb hComp.
pose s := r/2.
have hs : 0 < s by rewrite /s divr_gt0 ?ltr0n.
have hsr : s <= r by rewrite /s; lra.
have ho : 0 < omega := (euclidean_unit_ball_volumeE R m).2.
have hMs : 0 < mass s by rewrite mulr_gt0 ?exprn_gt0.
have hTot : mu s setT=(mass s)%:E.
  rewrite /measure_restrict setIT.
  have eB : B s=[set x : T | `|x-(0:T)| < s] by apply/seteqP; split=> x /=; rewrite inner_norm_topologyE.
  by rewrite eB euclidean_ball_measure.
have [hFs hRes] := @gt_ball_lp_restriction R m (0:T) 2 s r _ (ler1n R 2) hsr hF.
have hL i j : N s (A F i j) <= N s (Grad F).
  apply: (@finite_total_scalar_lp_norm_order R T (mu s) (hm s) (2:R)%:E
    _ _ (hb i j).1 hFs)=> x.
  rewrite (ger0_norm (inner_norm_nonnegative hH (F x))).
  exact (le_trans (@euclidean_coordinate_norm_bound R k j (F x (e i)))
    (@regularity_hom_column_le_norm R m k (F x) i)).
pose S := Num.sqrt (mass s).
have hS : 0 < S by rewrite /S sqrtr_gt0.
have hIs i j : `|b (e i) j| <= (4*N r (Grad Fg))/S.
  have [_ [_ hI]] := @mk2_7_6_finite_mass_l1_l2 R T (mu s) (hm s) (mass s) hMs hTot
    _ (hb i j).1.
  have hh := hI _ (hb i j).2.
  have hLe := le_trans hh (ler_wpM2l (ltW hS) (le_trans (hL i j) (le_trans hRes hComp))).
  rewrite normrM (ger0_norm (ltW hMs)) in hLe.
  have eM : mass s=S*S by rewrite -expr2 /S sqr_sqrtr ?ltW.
  have hp : (`|b (e i) j|*S)*S <= (4*N r (Grad Fg))*S.
    rewrite -mulrA -eM [(4*N r (Grad Fg))*S]mulrC.
    exact hLe.
  rewrite (ler_pM2r hS) in hp.
  by rewrite ler_pdivlMr.
have hNorm : NH b <= #|J|%:R*((4*N r (Grad Fg))/S).
  apply: le_trans (regularity_hom_norm_columns b) _.
  have h (i : 'I_m) : inner_norm hY (b (e i)) <= \sum_(j < k) ((4*N r (Grad Fg))/S).
    rewrite -(@inner_norm_topologyE R Y _ hY).
    apply: le_trans (EuclideanLebesgueHaar.euclidean_norm_coordinate_sum _) _.
    by apply: ler_sum=> j _; exact (hIs i j).
  have hsum : (\sum_(i < m) inner_norm hY (b (e i))) <=
      \sum_(i < m) \sum_(j < k) ((4*N r (Grad Fg))/S).
    by apply: ler_sum=> i _; exact (h i).
  have eSum : (\sum_(i < m) \sum_(j < k) ((4*N r (Grad Fg))/S)) =
      #|J|%:R*((4*N r (Grad Fg))/S).
    rewrite pair_bigA sumr_const cardT -cardE -mulr_natl; ring.
  by rewrite eSum in hsum.
pose D := Num.sqrt (omega*(1/2)^+m).
have hD : 0 < omega*(1/2)^+m by rewrite mulr_gt0 ?exprn_gt0 ?divr_gt0 ?ltr0n.
have eS : S = D*real_power r (m%:R/2).
  have eMass : mass s=(omega*(1/2)^+m)*r^+m.
    by rewrite /s exprMn mul1r; ring.
  rewrite /S eMass.
  exact: (@mk2_7_6_ball_sqrt_scaling R r _ m hr hD).
apply: le_trans hNorm _.
rewrite eS invfM real_power_negative_exponent //.
have e : #|J|%:R*(4*N r (Grad Fg)*(D^-1*(real_power r (m%:R/2))^-1)) =
    (4*#|J|%:R/D)*(real_power r (m%:R/2))^-1*N r (Grad Fg) by ring.
by rewrite e.
Qed.
End HalfBallMeanGradient.
