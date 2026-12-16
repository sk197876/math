(** Menne (2012), Lemma 6.3, p. 38. Sum the local power integrals
    over the finite cover and count the patches through each point. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralComparison MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  TotalScalarCutoff RealSubsetIntegralGraph FiniteSignedRealIntegral VectorDaniellPairingMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationCoverIntegral.
Variables (R : realType) (X : choiceType) (I : finType) (mu : set X -> \bar R).
Variables (U : set X) (F : I -> set X) (f : X -> R) (b : I -> R) (N : nat).
Local Notation integral A v := (is_measure_subset_integral mu A (real_total_integrand f) v%:E).
Local Notation local i := (total_scalar_cutoff (F i) f).
Local Notation total := (total_scalar_cutoff U f).
Local Notation members x := [pred i : I | `[< F i x >]].

Theorem menne_6_3_cover_integral_bounds :
  is_measure mu -> (forall x, 0 <= f x) -> (forall i, F i `<=` U) -> U `<=` \bigcup_i F i ->
  (forall x, (#|members x| <= N)%N) -> is_measure_measurable_function mu (real_total_integrand total) ->
  (forall i, integral (F i) (b i)) ->
  exists a, integral U a /\ a <= \sum_i b i <= N%:R*a.
Proof.
move=> measure_mu f0 inside covers multiplicity measured_total integral_F.
have cut_F i := (@real_subset_integral_total R X mu (F i) f (local i) (b i)%:E
  (@total_scalar_cutoff_on R X (F i) f) (@total_scalar_cutoff_off R X (F i) f)).1 (integral_F i).
have cut_sum : is_measure_integral mu (real_total_integrand (fun x => \sum_i local i x)) (\sum_i b i)%:E.
  exact: (@finite_signed_real_sum_integral R X I mu measure_mu (index_enum I) (fun i => local i) b (fun i _ => cut_F i)).
have values x : \sum_i local i x = (#|members x|)%:R*f x.
  transitivity (\sum_i if `[< F i x >] then f x else 0).
  - apply: eq_bigr=> i _; case: (boolP (`[< F i x >]))=> [/asboolP Fx|/asboolPn not_F].
    + exact: total_scalar_cutoff_on.
    exact: total_scalar_cutoff_off.
  by rewrite -big_mkcond sumr_const mulr_natl.
have pointwise x : total x <= \sum_i local i x <= N%:R*total x.
  rewrite values.
  case: (pselect (U x))=> [Ux|outside].
  - rewrite total_scalar_cutoff_on //; apply/andP; split.
    + have [i _ Fx] := covers x Ux.
      have positive : (0 < #|members x|)%N.
        apply/card_gt0P; exists i.
        change (is_true `[< F i x >]); by rewrite (asboolT Fx).
      have one : (1:R) <= (#|members x|)%:R by rewrite ler1n.
      by have h := @ler_wpM2r R (f x) (f0 x) _ _ one; rewrite mul1r in h.
    have upper : (#|members x|)%:R <= (N%:R : R) by rewrite ler_nat; exact: multiplicity x.
    exact: (@ler_wpM2r R (f x) (f0 x) _ _ upper).
  have empty : members x =i pred0.
    move=> i; change (`[< F i x >] = false).
    by apply/asboolPn=> Fx; exact: outside (inside i x Fx).
  by rewrite total_scalar_cutoff_off // (eq_card empty) card0 !mul0r mulr0 lexx.
have dominated x : `|total x| <= \sum_i local i x.
  have total0 : 0 <= total x.
    by case: (pselect (U x))=> Ux; [rewrite total_scalar_cutoff_on|rewrite total_scalar_cutoff_off].
  rewrite (ger0_norm total0); exact: (andP (pointwise x)).1.
have [a [cut_U _]] := @real_total_dominated_integral R X mu measure_mu total
  (fun x => \sum_i local i x) (\sum_i b i) measured_total cut_sum dominated.
have cut_scaled := real_total_integral_scale measure_mu (N%:R : R) cut_U.
have monotone (u v : X -> R) (x y : R) :
    is_measure_integral mu (real_total_integrand u) x%:E ->
    is_measure_integral mu (real_total_integrand v) y%:E -> (forall z, u z <= v z) -> x <= y.
  move=> I_x I_y order; rewrite -lee_fin.
  apply: (@measure_integral_monotone R X mu measure_mu _ _ _ _ I_x I_y).
  apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ (measure_almost_everywhere_true measure_mu)).
  move=> z _; exists (u z)%:E, (v z)%:E.
  by rewrite !real_total_integrand_graph lee_fin; split; [|split; last exact: order].
exists a; split.
- exact: ((@real_subset_integral_total R X mu U f total a%:E
    (@total_scalar_cutoff_on R X U f) (@total_scalar_cutoff_off R X U f)).2 cut_U).
apply/andP; split.
- exact: monotone cut_U cut_sum (fun x => (andP (pointwise x)).1).
exact: monotone cut_sum cut_scaled (fun x => (andP (pointwise x)).2).
Qed.

End InterpolationCoverIntegral.
