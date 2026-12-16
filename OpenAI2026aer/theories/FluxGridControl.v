(** OpenAI (2026), Lemma 6.2. The fraction of the cube that remains. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP
  RealMetricBackground InnerMetric InnerNorm GrassmannAbbreviations EuclideanInnerProduct Hom
  MetricClosedBalls CoveringFamilyUP CharacteristicFunctionUP CharacteristicFunctionSealed
  EuclideanLebesgueDimensions TopologicalBorel BorelFamilyBasic
  BorelFunctionUP BorelFunctionBasic.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow GaussianKernel GaussianTail ExcessTailWeight ChargeKernel FluxWindowGaussian FluxWindowPeak
  FluxWindowTest FluxWindowBranch FluxWindowPayment FluxTiltPrice
  GridScale GridBorel GridForest GridVolume GridDensity ContactBorelSource
  FluxDescendants FluxControlled FluxEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxGridControl.
Variable R : realType.

Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Variable m : nat.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation P := (pow (2* pi) (-(m%:R/2))).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Variables (x : X) (s L a : R).
Local Notation V := [the metricType R of X].
Local Notation G t := (@aer_gaussian R V x t m).
Local Notation M := (@aer_flux_window R L).
Local Notation C := ((5:R)*2^+m).
Local Notation cb := (@metric_closed_ball R V).
Variable Z : choiceType.
Variables (y : Z -> X) (f e : Z -> R).
Local Notation r z := (mdist x (y z) / s).
Local Notation g t z := (a*(f z* G t (y z))).
Local Notation tilt z := (g s z*(1+(r z)^+2)* e z).
Local Notation tail z := (C/L^+10*(g (2* s) z* e z)).
Hypotheses (sp : 0 < s) (ap : 0 < a) (cf : forall z, 0 <= f z <= 1)
  (en : forall z, 0 <= e z).
Variables (sigma : set Z -> \bar R) (mu N : set X -> \bar R) (cut : set X -> set Z).
Hypotheses (mm : is_measure sigma) (fn : @aer_contact_finite_measure R V mu).
Local Notation integrates h v := (is_measure_integral sigma (real_total_integrand h) v%:E).
Local Notation chi := (@CharacteristicFunction.value R Z).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation label := ({ffun 'I_m -> int}).
Local Notation J := [the countType of (nat * label)%type].
Variable t : 'I_m -> int.
Local Notation Q := (@aer_grid_cube R m t).
Local Notation d := (@aer_grid_density R m mu t).
Local Notation side := (@aer_grid_side R).
Local Notation dense := (@aer_flux_dense X J Q R setT d).
Local Notation controlled := (@aer_flux_controlled X J Q R setT d mu).
Variable i : J.
Local Notation b := (side i.1).

(** Source for [aer_flux_grid_bound]: blueprint eq:pk:cube-range.
    The mass estimate at an enlarged scale has already
    absorbed the loss under dilation. Divide by the
    volume of the chosen cube. *)
Lemma aer_flux_grid_bound (h : R) :
    1 <= L -> s <= b ->
    (mu (Q i) <= (L* E (-h)* s^+m)%:E)%E ->
    d i <= L^+2* E (-h).
Proof.
move=> l1 sb mass.
have lp := lt_le_trans ltr01 l1.
have mp := exprn_gt0 m sp.
have ep := real_exponential_positive laws (-h).
have vp := exprn_gt0 m (lt_le_trans sp sb).
rewrite (@aer_grid_mass R m mu (aer_contact_is_measure fn)
  (aer_contact_finite fn) t i) lee_fin in mass.
rewrite -(ler_pM2r vp).
apply: le_trans mass _.
apply: ler_pM (ltW (mulr_gt0 lp ep)) (ltW mp) _ (lerXn2r _ (ltW sp)
  (le_trans (ltW sp) sb) sb).
by rewrite (ler_pM2r ep) expr2; exact (ler_peMl (ltW lp) l1).
Qed.

(** Source for [aer_flux_grid_control]: blueprint eq:pk:flux-upper
    through eq:pk:reverse-fraction. Split the chart over the
    cube after choosing the high descendants. Both of the
    resulting sets are Borel. *)
Theorem aer_flux_grid_control (p K L0 h z : R) (j k : nat)
    (Y W U F : Z -> R) (u v w g0 v2 : R) :
    16 <= L -> 1 <= Lg L -> 1 <= M -> 2 < p -> 0 < z -> z^+2 = E (-h) ->
    (k+10)%:R <= (p-2)* j%:R ->
    E (-h) <= (L^+(j+j+10+4+2))^-1 ->
    C* P*(40* M)^+m <= L -> C*(L0* pow 2 (K-2)) <= L ->
    16*(M* s) < b <= 40*(M* s) -> cb x (M* s) `<=` Q i ->
    (mu (Q i) <= (L* E (-h)* s^+m)%:E)%E ->
    (forall H, H `<=` Q i -> (N H <= L%:E * vol H + mu H)%E) ->
    (forall H, H `<=` Q i -> borel_set H ->
      exists a0, N H = a0%:E /\ integrates (fun z0 => L/b^+m*(a* chi (cut H) z0)) (L/b^+m* a0)) ->
    (forall H, H `<=` Q i -> borel_set H ->
      exists a0, (a0%:E <= mu H)%E /\ integrates (fun z0 => a*(chi (cut H) z0* e z0)) a0) ->
    (forall H, H `<=` Q i -> forall z0,
      f z0 != 0 -> H (y z0) -> cut H z0) ->
    (forall H, H `<=` Q i -> forall z0, cut H z0 ->
      0 <= Y z0 /\ g s z0* pow (Y z0) p <= W z0) ->
    u <= L^+2* E (-h) -> E (-h)/L <= g0 ->
    v2 <= L0* pow 2 (K-2)* E (-h) -> w <= L^+k* pow z p ->
    integrates U u -> integrates F g0 -> integrates W w -> integrates (fun z0 => tilt z0) v ->
    integrates (fun z0 => g (2* s) z0* e z0) v2 ->
    (forall z0, 0 <= W z0) ->
    measure_almost_everywhere sigma [set z0 |
      [ /\ 0 <= U z0, U z0 <= g s z0*(Y z0)^+2 &
        (F z0)^+2 <= U z0* tilt z0 ]] ->
    controlled i (E (-h)) (L^+(j+j+10+4+2)* E (-h)) L.
Proof.
move=> size logl big p2 zp zz rate tiny peak room /andP[low upper] inside
  mass order mw ew keep control first flux cap budget iu iF iw iv iv2 nn pt.
have l1 := le_trans (ler1n R 16) size.
have ms := ler_peMl (ltW sp) big.
have sb := le_trans ms (le_trans (ler_peMl (le_trans (ltW sp) ms)
  (ler1n R 16)) (ltW low)).
have bp := lt_le_trans sp sb.
pose threshold := L^+(j+j+10+4+2)* E (-h).
pose H := \bigcup_(j0 in dense i threshold) Q j0.
pose D := Q i `\` H.
have sub : H `<=` Q i := @aer_flux_inside X J Q R setT d i threshold.
have hb : borel_set H.
  apply: borel_set_countable_union; first exact: countableP.
  by move=> j0 _; exact (@aer_grid_borel R m t j0).
have db : borel_set D := borel_family_difference (borel_sets_family X)
  (@aer_grid_borel R m t i) hb.
have ds : D `<=` Q i by move=> z0 [].
have [r [nh ir]] := mw _ sub hb.
have [c [nd ic]] := ew _ ds db.
have [pay [w0 [tail0 it]]] := @aer_flux_weighted_tilt R m x s L a Z y f e
  sp ap cf en sigma mm v v2 h L0 K l1 room cap iv iv2.
have [measure0 bor fin] := fn.
have dens := @aer_grid_densities R m mu measure0 bor fin t.
have val0 := @aer_grid_mass R m mu measure0 fin t i.
have high := aer_flux_grid_bound l1 sb mass.
rewrite -zz in tiny high first flux pay tail0.
change (controlled i (E (-h)) threshold L).
rewrite -zz.
apply: (@aer_flux_estimate X J Q fst (@aer_grid_forest R m t) R setT d mu vol N dens
  Z sigma mm i L z p (b^+m) c threshold r j k (fun z0 => g s z0) Y _ W _ _ U F _
  u g0 v w w0 (ltac:(by [])) size p2 zp (exprn_gt0 m bp) rate _ tiny
  order val0 high nd nh first flux pay budget tail0 iu iF iv ir iw it ic).
- by rewrite zz.
apply: (measure_almost_everywhere_mono mm _ pt)=> z0 [un bound sq].
apply: (@aer_flux_window_branch R m x s L a Z y f e sp ap cf en b p
  (cut H) (cut D) Y W U F z0 l1 logl bp upper peak _ (control _ sub z0)
  (nn z0) un bound sq).
move=> nz near; case: (pselect (H (y z0)))=> high0.
- left; exact (keep _ sub _ nz high0).
right; exact (keep _ ds _ nz (conj (inside _ near) high0)).
Qed.
End FluxGridControl.
