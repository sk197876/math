(** MK2, Lemma 6.11, p. 19. After the adjoint estimate
    has been passed to bounded Lp tests, truncate the positive
    tests in the duality formula and apply Hölder's inequality. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureIntegralUP
  SummableRealFunctionUP MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic PartialScalarProduct TotalScalarPairing MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness ExtendedRealBoundsUP ExtendedRealOrderLimit
  RealErrorOrderLimit TotalIncreasingIntegralSupremum TotalScalarLpUP TotalScalarLpClosure
  TotalScalarLpFiniteSeminorm PositiveFiniteLpStrictOrder TotalScalarMeasurability
  FunctionLatticeUP TotalPositiveDualBound ConjugateExponents RealPower RadialHolderExtensionPolar.
From GT2001 Require Import SobolevLonePassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointBoundedDuality.
Variables (R : realType) (E : choiceType) (mu : set E -> \bar R).
Hypothesis hm : is_measure mu.
Variables p mass C : R.
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E) (hC : 0 <= C).
Local Notation q := (finite_conjugate_exponent p).
Local Notation L t := (total_scalar_lp mu t%:E).
Local Notation N t := (finite_total_scalar_lp_norm mu t%:E).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a).

Theorem mk2_6_11_lone_bound_from_bounded_adjoint_tests (u : E -> R) b :
  L 1 u -> (forall x, 0 <= u x) -> Int u b%:E ->
  (forall f : E -> R, L p f -> (forall x, 0 <= f x) ->
    (exists M, forall x, f x <= M) -> N p f <= 1 ->
    exists a : R, Int (fun x => u x*f x) a%:E /\ a <= C) ->
  L q u /\ N q u <= C /\ b <= real_power mass p^-1*C.
Proof.
move=> hu hu0 hb hApp.
have hq := finite_conjugate_exponent_strict hp.
have hConj : finite_conjugate_exponent q=p.
  have hp0 : 0 < p-1 by rewrite subr_gt0.
  have hq0 : 0 < q-1 by rewrite subr_gt0.
  rewrite /finite_conjugate_exponent.
  have e : p/(p-1)-1=(p-1)^-1 by field; rewrite gt_eqF.
  by rewrite e invrK divfK ?gt_eqF.
have hBound : nonnegative_total_pairing_bound mu p%:E u C%:E.
  move=> f hf hf0 hfN z hz.
  pose fN j x := Num.min (f x) j%:R.
  have h0 j x : 0 <= fN j x by rewrite /fN le_min hf0 ler0n.
  have hLe j x : fN j x <= f x by rewrite /fN ge_min lexx.
  have hMeas j : is_measure_measurable_function mu (total_scalar_function (fN j)).
    exact: (@function_lattice_truncation R E _ (@total_scalar_measurable_lattice R E mu hm)
      j%:R f (ler0n R j) hf.2.1).
  have hL j : L p (fN j).
    apply: (@total_scalar_lp_domination R E mu hm p%:E f _ hf (hMeas j))=> x.
    by rewrite (ger0_norm (h0 j x)) (ger0_norm (hf0 x)); exact: hLe j x.
  have hNorm j : N p (fN j) <= 1.
    have h := @finite_total_scalar_lp_norm_order R E mu hm p%:E _ _ (hL j) hf
      (fun x => ltac:(by rewrite (ger0_norm (h0 j x)) (ger0_norm (hf0 x)); exact: hLe j x)).
    apply: le_trans h _.
    have eOne : ((1:R)%:E : \bar R) = 1%E by [].
    by move: hfN; rewrite -(@finite_total_scalar_lp_norm_exact R E mu hm p%:E f hf) -eOne lee_fin.
  have hBnd j : exists M, forall x, fN j x <= M.
    exists (j%:R : R)=> x; by rewrite /fN ge_min lexx orbT.
  have [v hv] := choice (fun j => hApp _ (hL j) (h0 j) (hBnd j) (hNorm j)).
  pose s := ereal_sup [set z0 | exists n, z0=(v n)%:E].
  have hs : is_extended_real_supremum [set z0 | exists n, z0=(v n)%:E] s.
    constructor; first exact: ereal_sup_ubound.
    by move=> d hd; apply/ereal_supP.
  have hS : (s <= C%:E)%E.
    apply: (@extended_real_supremum_least R _ _ hs)=> _ [j ->]; by rewrite lee_fin; exact: (hv j).2.
  have hPos j x : (0 <= (u x*fN j x)%:E)%E by rewrite lee_fin mulr_ge0 ?hu0 ?h0.
  have hInc x : extended_increases_to (fun j => (u x*fN j x)%:E) (u x*f x)%:E.
    split.
    - move=> j l hj.
      rewrite lee_fin; apply: (@ler_wpM2l R (u x) (hu0 x)).
      rewrite /fN; apply: le_min2; first exact: lexx.
      by rewrite ler_nat.
    apply: real_error_extended_order_limit=> e he.
    pose j := Num.bound (f x).
    have hJ : f x < j%:R by apply: archi_boundP; exact: hf0 x.
    exists j=> l hl.
    have hF : f x <= l%:R.
      apply: ltW (lt_le_trans hJ _); by rewrite ler_nat.
    by rewrite /fN min_l ?subrr ?normr0.
  have hGraph (g : E -> R) x a : partial_function_graph (partial_function_total (fun y => (g y)%:E)) x a <-> partial_function_graph (real_total_integrand g) x a.
    by rewrite real_total_integrand_graph.
  have hIn j : is_measure_integral mu (partial_function_total (fun x => (u x*fN j x)%:E)) (v j)%:E.
    apply: (measure_integral_graph_equivalent _ (hv j).1)=> x a.
    exact: iff_sym (hGraph _ x a).
  have hI0 := @total_increasing_integral_supremum R E mu hm
    (fun j x => (u x*fN j x)%:E) (fun x => (u x*f x)%:E) (fun j => (v j)%:E) s
    hPos hInc hIn hs.
  have hI : Int (fun x => u x*f x) s.
    apply: (measure_integral_graph_equivalent _ hI0)=> x a.
    exact: (hGraph _ x a).
  have hZ : Int (fun x => u x*f x) z.
    exact: (measure_integral_graph_equivalent (@total_scalar_product_integrand_graph R E u f) hz).
  by rewrite -(measure_integral_unique hI hZ).
have hQ := @positive_finite_density_norm_bound R E mu hm q u C%:E hq hu0 hu.2.2.2
  ltac:(by rewrite hConj).
have hLq : L q u.
  split; first by rewrite lee_fin ltW.
  split; first exact: hu.2.1.
  split; last exact: hu.2.2.2.
  exact: le_lt_trans hQ (ltry _).
have hNq := @finite_total_scalar_lp_norm_exact R E mu hm q%:E u hLq.
rewrite -hNq lee_fin in hQ.
split=> //; split=> //.
have [a [ha hA]] := @gt_7_5_finite_mass_lone_bound R E mu hm q hq mass u hMass0 hMass hLq.
have e : (fun x => `|u x|) = u by apply: funext=> x; rewrite ger0_norm.
rewrite e in ha.
have ea : a=b := EFin_inj (measure_integral_unique ha hb).
apply: le_trans (ler_norm b) _.
apply: le_trans _ (@ler_wpM2l R _ (real_power_nonnegative _ _) _ _ hQ).
by move: hA; rewrite ea hConj.
Qed.
End AdjointBoundedDuality.
