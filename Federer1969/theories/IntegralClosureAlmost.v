(** Federer (1969), 4.2.16, p. 413: from
      int*_0^b sum_i F_K[(T - Q_i) restricted to E_r] dL^1 r < oo
    for 0 < b < oo, Federer infers that
      lim_i F_K[(T - Q_i) restricted to E_r] = 0
    for L^1 almost all r.  The proofs of 4.2.16 in this directory choose
    Q_i with F_K(T - Q_i) small, without a summable sequence, and use the
    following form of this inference: if nonnegative functions G_i
    satisfy
      int*_0^b G_i dL^1 <= (b + L) c_i      whenever 0 < b,
    and the numbers c_i take arbitrarily small values, then for L^1
    almost all r > 0 the values G_i(r) take arbitrarily small values.
    The proof combines the estimate of a superlevel set by an upper
    integral, 2.4.3 and 2.4.5, pp. 81–84, with the countable union of null
    sets, 2.1.2, p. 53, and 2.3.1, p. 72. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialFunctionExtensionality MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralBounds
  MeasureSubsetIntegral ZeroUpperIntegral LebesgueScalarMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralClosureAlmost.
Variable R : realType.
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (lebesgue_scalar_is_measure R).

(** Source for [integral_closure_zero_extension_total]: Federer
    2.4.10, p. 85, the function f_A equal to f on A and to 0 on X ~ A,
    used for the upper integrals over (0,b) in 4.2.16, p. 413.
    Supporting lemma: for a total function f, f_A is the total function
    r -> (f(r) if r in A, 0 otherwise). *)
Lemma integral_closure_zero_extension_total (A : set R) (G : R -> \bar R) :
  partial_function_zero_extension (0 : \bar R) A (partial_function_total G) =
  partial_function_total (fun r => if `[< A r >] then G r else 0%E).
Proof.
apply: partial_function_graph_extensionality => r y.
rewrite partial_function_zero_extension_graph /=.
case: (asboolP (A r)) => hr.
- split; first by case=> [[_ ->]|[]].
  by move=> <-; left.
- split; first by case=> [[]|[_ ->]].
  by move=> <-; right.
Qed.

(** Source for [integral_closure_extended_small]: Federer 2.1.1,
    p. 51, order of the extended real numbers.  Supporting lemma for
    "lim_i ... = 0 for L^1 almost all r", 4.2.16, p. 413: an extended
    real number x with 0 <= x <= delta for every delta > 0 is zero. *)
Lemma integral_closure_extended_small (x : \bar R) :
  (0 <= x)%E -> (forall delta, 0 < delta -> (x <= delta%:E)%E) -> x = 0%E.
Proof.
move=> hNonnegative hSmall; apply/eqP; rewrite eq_le hNonnegative andbT.
by apply/lee_addgt0Pr => delta hDelta; rewrite add0e; exact: hSmall.
Qed.

(** Source for [integral_closure_superlevel_null]: Federer 4.2.16,
    p. 413, the inference "hence lim_i F_K[(T - Q_i) restricted to E_r]
    = 0 for L^1 almost all r" from the displayed integral estimate.
    Supporting lemma (paraphrase): if int*_0^b G_i dL^1 <= (b + L) c_i
    for every i, the numbers c_i take arbitrarily small values and
    b + L > 0, then the set of r in (0,b) with G_i(r) >= 1/(k+1) for
    every i is L^1 null.  The superlevel set is estimated by the upper
    integral, 2.4.3 and 2.4.5, pp. 81–84. *)
Lemma integral_closure_superlevel_null (G : nat -> R -> \bar R)
    (c : nat -> R) (L b : R) (k : nat) :
  0 < b + L -> (forall i r, (0 <= G i r)%E) ->
  (forall i, (measure_subset_upper_integral L1 `]0%R, b[
    (partial_function_total (G i)) <= ((b + L) * c i)%:E)%E) ->
  (forall epsilon, 0 < epsilon -> exists i, c i < epsilon) ->
  L1 (`]0, b[ `&` [set r | forall i, ((k.+1%:R)^-1%:E <= G i r)%E]) = 0%E.
Proof.
move=> hbL hG hBound hc.
set Bad := _ `&` _.
have hLevel : 0 < (k.+2%:R : R)^-1 by rewrite invr_gt0 ltr0n.
have hStrict : (k.+2%:R : R)^-1 < (k.+1%:R)^-1.
  by rewrite ltf_pV2 ?posrE ?ltr0n // ltr_nat.
have hEach i : (L1 Bad <= (k.+2%:R * ((b + L) * c i))%:E)%E.
  pose f := fun r => if `[< `]0, b[ r >] then G i r else 0%E.
  have hf r : (0 <= f r)%E by rewrite /f; case: ifP.
  have hChebyshev := @nonnegative_upper_integral_superlevel_bound R R L1
    hL1 f (k.+2%:R)^-1 hf hLevel.
  have hSubset : Bad `<=` [set r | ((k.+2%:R)^-1%:E < f r)%E].
    move=> r [hr hAll]; rewrite /f /= (asboolT hr).
    by apply: (lt_le_trans _ (hAll i)); rewrite lte_fin.
  have hMono := measure_mono hL1 hSubset.
  have hScaled : ((k.+2%:R)^-1%:E * L1 Bad <=
      ((b + L) * c i)%:E)%E.
    apply: (le_trans (lee_wpmul2l _ hMono)).
      by rewrite lee_fin ltW.
    apply: (le_trans hChebyshev).
    rewrite /f -integral_closure_zero_extension_total.
    exact: hBound.
  have hFactor : (0 <= (k.+2%:R : R)%:E)%E by rewrite lee_fin ler0n.
  have hMul := lee_wpmul2l hFactor hScaled.
  by rewrite muleA -EFinM mulfV ?pnatr_eq0 // mul1e -EFinM in hMul.
apply: integral_closure_extended_small.
  exact: (measure_nonnegative hL1 Bad).
move=> delta hDelta.
have hFactor : 0 < k.+2%:R * (b + L) by rewrite mulr_gt0 ?ltr0n.
have hNonzero := lt0r_neq0 hFactor.
have [i hi] := hc (delta / (k.+2%:R * (b + L))) (divr_gt0 hDelta hFactor).
rewrite -(ltr_pM2l hFactor) mulrCA divff // mulr1 in hi.
apply: (le_trans (hEach i)); rewrite lee_fin mulrA.
exact: ltW hi.
Qed.

(** Source for [integral_closure_almost_infimum]: Federer 4.2.16,
    p. 413: from "int*_0^b sum_i F_K[(T - Q_i) restricted to E_r]
    dL^1 r < oo for 0 < b < oo" Federer infers "lim_i F_K[(T - Q_i)
    restricted to E_r] = 0 for L^1 almost all r".  Supporting lemma, a
    variant of this inference (paraphrase): if 0 <= L, the functions G_i
    are nonnegative, int*_0^b G_i dL^1 <= (b + L) c_i for every b > 0 and
    every i, and the numbers c_i take arbitrarily small values, then for
    L^1 almost all r > 0 the values G_i(r) take arbitrarily small
    values.  The summable sequence of the book is replaced by a sequence
    with small F_K(T - Q_i); the exceptional set is a countable union of
    null sets, 2.1.2, p. 53, and 2.3.1, p. 72. *)
Theorem integral_closure_almost_infimum (G : nat -> R -> \bar R)
    (c : nat -> R) (L : R) :
  0 <= L -> (forall i r, (0 <= G i r)%E) ->
  (forall b, 0 < b -> forall i, (measure_subset_upper_integral L1 `]0%R, b[
    (partial_function_total (G i)) <= ((b + L) * c i)%:E)%E) ->
  (forall epsilon, 0 < epsilon -> exists i, c i < epsilon) ->
  measure_almost_everywhere L1 [set r | 0 < r ->
    forall epsilon, 0 < epsilon -> exists i, (G i r < epsilon%:E)%E].
Proof.
move=> hL hG hBound hc.
pose Bad (p : nat * nat) := `]0, p.1.+1%:R[ `&`
  [set r | forall i, ((p.2.+1%:R)^-1%:E <= G i r)%E].
have hNull p : measure_almost_everywhere L1 (~` Bad p).
  rewrite /measure_almost_everywhere setCK.
  apply: (integral_closure_superlevel_null (L := L) p.2 _ hG _ hc).
    by rewrite (lt_le_trans (ltr0Sn _ p.1)) // lerDl.
  by apply: hBound; rewrite ltr0n.
apply: (measure_almost_everywhere_mono hL1 _
  (measure_almost_everywhere_countable hL1 (countableP setT)
    (fun p _ => hNull p))).
move=> r hr hr0 epsilon hEpsilon.
apply: contrapT => hNone.
have hAll i : (epsilon%:E <= G i r)%E.
  by rewrite leNgt; apply/negP => hi; apply: hNone; exists i.
have hr0' := ltW hr0.
pose N := Num.Def.archi_bound r.
pose k := Num.Def.archi_bound epsilon^-1.
have hN : r < N.+1%:R.
  by rewrite (lt_le_trans (archi_boundP hr0')) // ler_nat.
have hk : (k.+1%:R)^-1 < epsilon.
  have hInverse : 0 <= epsilon^-1 by rewrite invr_ge0 ltW.
  rewrite invf_plt ?posrE ?ltr0n //.
  by rewrite (lt_le_trans (archi_boundP hInverse)) // ler_nat.
apply: (hr (N, k) I); split.
  by rewrite /= in_itv /= hr0.
move=> i; apply: le_trans (hAll i).
by rewrite lee_fin ltW.
Qed.

End IntegralClosureAlmost.
