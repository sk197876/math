(** Giusti (2003), Lemma 2.3, p. 60.
    The two applications of Holder are to sums over the stopped cubes.
    This weighted form uses the actual nonnegative sum of the terms. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  RealPower WeightedArithmeticGeometricMean.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Holder.
Variables (R : realType) (I : choiceType).
Variable D : set I.
Variables f g : I -> R.
Hypotheses (hf : forall i, D i -> 0 <= f i) (hg : forall i, D i -> 0 <= g i).
Local Notation Sum h := (nonnegative_sum D (fun i => (h i)%:E)).

Theorem giusti_2_3_weighted_sum_holder (alpha beta S T : R) :
  0 < alpha -> 0 < beta -> alpha+beta = 1 -> 0 < S -> 0 < T ->
  (Sum f <= S%:E)%E -> (Sum g <= T%:E)%E ->
  (Sum (fun i => (real_power (f i) alpha * real_power (g i) beta)%R)
   <= (real_power S alpha * real_power T beta)%:E)%E.
Proof.
move=> ha hb eab hS hT hF hG.
pose C := real_power S alpha * real_power T beta.
pose a := alpha/S.
pose b := beta/T.
have hc : 0 <= C := mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have ha0 : 0 <= a := ltW (divr_gt0 ha hS).
have hb0 : 0 <= b := ltW (divr_gt0 hb hT).
have hTerm i : D i -> real_power (f i) alpha * real_power (g i) beta <=
    C*(a*f i+b*g i).
  move=> hi.
  have hx : 0 <= f i/S := divr_ge0 (hf hi) (ltW hS).
  have hy : 0 <= g i/T := divr_ge0 (hg hi) (ltW hT).
  have h := @weighted_arithmetic_geometric_mean R alpha beta _ _ ha hb eab hx hy.
  have e1 : S*(f i/S) = f i by rewrite mulrCA mulfV ?mulr1 ?lt0r_neq0.
  have e2 : T*(g i/T) = g i by rewrite mulrCA mulfV ?mulr1 ?lt0r_neq0.
  have e : C*(real_power (f i/S) alpha * real_power (g i/T) beta) =
      real_power (f i) alpha * real_power (g i) beta.
    rewrite /C.
    transitivity ((real_power S alpha * real_power (f i/S) alpha)*
      (real_power T beta * real_power (g i/T) beta)); first by ring.
    by rewrite -(@real_power_product R S _ alpha (ltW hS) hx)
      -(@real_power_product R T _ beta (ltW hT) hy) e1 e2.
  have eAB : a*f i+b*g i = alpha*(f i/S)+beta*(g i/T).
    rewrite /a /b; ring.
  rewrite -e eAB.
  exact: (@ler_wpM2l R C hc _ _ h).
have hBound := @nonnegative_sum_mono R I D
  (fun i => (real_power (f i) alpha * real_power (g i) beta)%:E)
  (fun i => (C*(a*f i+b*g i))%:E)
  ltac:(move=> i hi; rewrite lee_fin; exact: hTerm hi).
apply: le_trans hBound _.
have e :
    (fun i => (C*(a*f i+b*g i))%:E) =
    (fun i => (C%:E*(a%:E*(f i)%:E+b%:E*(g i)%:E))%E).
  apply: funext=> i; by rewrite -?EFinM -?EFinD -?EFinM.
rewrite e.
have hFn i : D i -> (0 <= (f i)%:E)%E by move=> hi; rewrite lee_fin; exact: hf.
have hGn i : D i -> (0 <= (g i)%:E)%E by move=> hi; rewrite lee_fin; exact: hg.
have hAn i : D i -> (0 <= a%:E*(f i)%:E)%E.
  move=> hi; rewrite -EFinM lee_fin; exact: mulr_ge0 ha0 (hf hi).
have hBn i : D i -> (0 <= b%:E*(g i)%:E)%E.
  move=> hi; rewrite -EFinM lee_fin; exact: mulr_ge0 hb0 (hg hi).
have hSum i : D i -> (0 <= a%:E*(f i)%:E+b%:E*(g i)%:E)%E.
  by move=> hi; exact: adde_ge0 (hAn i hi) (hBn i hi).
rewrite (@nonnegative_sum_scale R I D _ C hc hSum)
  (@nonnegative_sum_add R I D _ _ hAn hBn)
  (@nonnegative_sum_scale R I D _ a ha0 hFn)
  (@nonnegative_sum_scale R I D _ b hb0 hGn).
have haE : (0 <= a%:E)%E by rewrite lee_fin.
have hbE : (0 <= b%:E)%E by rewrite lee_fin.
have hA := lee_wpmul2l haE hF.
have hB := lee_wpmul2l hbE hG.
rewrite -EFinM /a divfK ?lt0r_neq0 // in hA.
rewrite -EFinM /b divfK ?lt0r_neq0 // in hB.
have h := leeD hA hB.
rewrite -EFinD eab in h.
have hcE : (0 <= C%:E)%E by rewrite lee_fin.
by move: (lee_wpmul2l hcE h); rewrite mule1.
Qed.
End Holder.
