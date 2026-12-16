(** Kolasiński, Lemma 9.16. Decompose the thin cylinder into
    the bad set, the part over a base hole, and the good
    fibres where the sheet remainder is null. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit RealPowerHalfNatural.
From MK2 Require Import DecayExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayOmittedMass.
Variables (R : realType) (X Y : choiceType) (p : X -> Y).
Variables (mu remainder : set X -> \bar R) (nu : set Y -> \bar R).
Variables (A B thin wide : set X) (base good : set Y).
Local Notation hole := (base `\` good).
Local Notation good_hole := (A `&` thin `&` (p @^-1` hole)).
Local Notation bad := (B `&` wide).
Local Notation good_fibres := (A `&` (p @^-1` good)).
Local Notation cylinder := (thin `&` (p @^-1` base)).

Theorem mk2_9_16_holes_and_omitted_mass (M : R) :
  is_measure mu -> is_measure remainder -> is_measure nu ->
  (forall D, (remainder D <= mu D)%E) -> remainder good_fibres = 0%E ->
  thin `<=` wide -> thin `<=` A `|` B ->
  (mu bad <= M%:E)%E -> (nu hole+mu good_hole <= M%:E)%E ->
  (nu hole+remainder cylinder <= (3*M)%:E)%E.
Proof.
move=> measure_mu measure_remainder measure_nu dominates vanish wide_contains partition bad_upper hole_upper.
have cover : cylinder `<=` bad `|` (good_hole `|` good_fibres).
  move=> z [thin_z base_z].
  case: (partition z thin_z)=> [Az|Bz]; last by left; split=> //; exact: wide_contains.
  right; case: (pselect (good (p z)))=> [good_z|hole_z].
  - by right; split.
  by left; split; [split|split].
have measure_cover := @measure_binary_cover R X remainder measure_remainder cylinder bad
  (good_hole `|` good_fibres) cover.
have rest_cover := @measure_binary_cover R X remainder measure_remainder (good_hole `|` good_fibres)
  good_hole good_fibres (fun z hz => hz).
rewrite vanish adde0 in rest_cover.
have omitted : (remainder cylinder <= mu bad+mu good_hole)%E.
  apply: le_trans measure_cover _.
  exact: leeD (dominates _) (le_trans rest_cover (dominates _)).
have defect_upper : (mu good_hole <= M%:E)%E.
  apply: le_trans _ hole_upper.
  by have bound := leeD (measure_nonnegative measure_nu hole) (lexx (mu good_hole)); rewrite add0e in bound.
have remainder_upper : (remainder cylinder <= (2*M)%:E)%E.
  have bound := le_trans omitted (leeD bad_upper defect_upper).
  have scale : M+M = 2*M by ring.
  by rewrite -EFinD scale in bound.
have nu_upper : (nu hole <= M%:E)%E.
  apply: le_trans _ hole_upper.
  by have bound := leeD (lexx (nu hole)) (measure_nonnegative measure_mu good_hole); rewrite adde0 in bound.
have total := leeD nu_upper remainder_upper.
have scale : M+2*M = 3*M by ring.
by rewrite -EFinD scale in total.
Qed.

End DecayOmittedMass.

Section DecayOmittedMassNormalisation.
Variables (R : realType) (X Y : choiceType) (p : X -> Y) (k : nat).
Variables (mu remainder : set X -> \bar R) (nu : set Y -> \bar R).
Variables (A B thin wide : set X) (base good : set Y).
Variables (s GammaM Gamma tilt xi : R).
Local Notation hole := (base `\` good).
Local Notation good_hole := (A `&` thin `&` (p @^-1` hole)).
Local Notation cylinder := (thin `&` (p @^-1` base)).
Local Notation radius := (((2:R)^+9)*s).
Local Notation psi := (fine (mk2_9_8_normalised_excess radius k tilt%:E)).
Local Notation Delta := (((2:R)^+9)^+k*Num.max 1 GammaM*Gamma).

Theorem mk2_9_16_holes_and_omitted_mass_at_scale :
  0 < s -> 0 <= GammaM -> 0 <= Gamma -> 0 <= tilt -> psi <= xi ->
  is_measure mu -> is_measure remainder -> is_measure nu ->
  (forall D, (remainder D <= mu D)%E) -> remainder (A `&` (p @^-1` good)) = 0%E ->
  thin `<=` wide -> thin `<=` A `|` B ->
  (mu (B `&` wide) <= (Gamma*tilt)%:E)%E ->
  (nu hole+mu good_hole <= GammaM%:E*mu (B `&` thin))%E ->
  (nu hole+remainder cylinder <= (3*Delta*s^+k*xi^+2)%:E)%E.
Proof.
move=> s0 GammaM0 Gamma0 tilt0 xi_bound measure_mu measure_remainder measure_nu dominates vanish
  wide_contains partition bad_upper hole_upper.
have radius0 : 0 < radius := mulr_gt0 (exprn_gt0 9 (ltr0n R 2)) s0.
have tilt_finite : (0 <= tilt%:E < +oo)%E by rewrite lee_fin tilt0 ltry.
have [psi0 [_ square]] := @mk2_9_8_normalised_excess_square R radius k _ radius0 tilt_finite.
have power_square : ((Num.sqrt radius)^+k)^+2 = radius^+k.
  by rewrite -exprM [(k*2)%N]mulnC exprM sqr_sqrtr ?ltW.
rewrite real_power_half_natural // exprMn power_square in square.
pose M := Delta*s^+k*psi^+2.
have common : M = Num.max 1 GammaM*(Gamma*tilt).
  rewrite [tilt in RHS](EFin_inj square) /M [radius^+k]exprMn.
  ring.
have Gamma_tilt0 := mulr_ge0 Gamma0 tilt0.
have max1 : 1 <= Num.max 1 GammaM by rewrite le_max lexx.
have maxM : GammaM <= Num.max 1 GammaM by rewrite le_max lexx orbT.
have bad_bound : (mu (B `&` wide) <= M%:E)%E.
  apply: le_trans bad_upper _; rewrite lee_fin common.
  by have bound := ler_wpM2r Gamma_tilt0 max1; rewrite mul1r in bound.
have hole_bound : (nu hole+mu good_hole <= M%:E)%E.
  have included : B `&` thin `<=` B `&` wide by move=> z [Bz thin_z]; split=> //; exact: wide_contains.
  have thin_order := measure_mono measure_mu included.
  have smaller := le_trans thin_order bad_upper.
  apply: le_trans hole_upper _.
  have scale := lee_wpmul2l (ltac:(by rewrite lee_fin) : (0 <= GammaM%:E)%E) smaller.
  have numeric : GammaM*(Gamma*tilt) <= M.
    rewrite common; exact: (@ler_wpM2r R (Gamma*tilt) Gamma_tilt0 _ _ maxM).
  have numeric_E : ((GammaM*(Gamma*tilt))%:E <= M%:E)%E by rewrite lee_fin.
  rewrite -EFinM in scale.
  exact: le_trans scale numeric_E.
have bound := @mk2_9_16_holes_and_omitted_mass R X Y p mu remainder nu A B thin wide base good M
  measure_mu measure_remainder measure_nu dominates vanish wide_contains partition bad_bound hole_bound.
have regroup : 3*M = (3*Delta*s^+k)*psi^+2 by rewrite /M; ring.
apply: le_trans bound _; rewrite lee_fin regroup.
have power0 := exprn_ge0 k (exprn_ge0 9 (ler0n R 2)).
have Delta0 : 0 <= Delta := mulr_ge0 (mulr_ge0 power0 (le_trans ler01 max1)) Gamma0.
have scale0 : 0 <= 3*Delta*s^+k :=
  mulr_ge0 (mulr_ge0 (ler0n R 3) Delta0) (exprn_ge0 k (ltW s0)).
have sqr_le : psi^+2 <= xi^+2 by rewrite (ler_sqr psi0 (le_trans psi0 xi_bound)).
exact: (@ler_wpM2l R (3*Delta*s^+k) scale0 _ _ sqr_le).
Qed.

End DecayOmittedMassNormalisation.
