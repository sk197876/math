(** Kolasiński, Lemma 10.5, the limit of the jets at the origin.
    Take the limit on each sequence of halved radii. Compare two
    such sequences at adjacent scales to identify their limits. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology ring.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP
  NormGeometricIncrementLimit NormGeometricLimitError GeometricPowerBounds RecurrentContraction
  RealPower RealPowerExponentOrder RealPowerNaturalHausdorff RealPowerPositiveBaseIterate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetRadiusLimits.
Variables (R : realType) (Y : lmodType R) (N : Y -> R) (hN : is_real_norm N).
Local Notation X := (real_norm_metric_space hN).
Variables (f : R -> Y) (r p Gamma : R).
Local Notation half := ((2:R)^-1).
Local Notation scale s j := (half^+j*s).
Local Notation P s := (real_power s p).

Theorem mk2_10_5_jet_limit_of_adjacent_scales :
  is_complete_metric_space [the metricType R of X] -> 0 < r -> 1 <= p -> 0 <= Gamma ->
  (forall s t, 0 < s < r -> 0 < t < r -> s <= t <= 2*s ->
    N (f s-f t) <= Gamma*P s) ->
  exists v : Y, forall s, 0 < s < r -> N (f s-v) <= 2*Gamma*P s.
Proof.
move=> complete r0 p1 Gamma0 adjacent.
have p0 := lt_le_trans ltr01 p1.
have two0 := @ltr0n R 2.
have half0 : 0 < half by rewrite invr_gt0.
have half1 : half < 1 by rewrite -[ltRHS]invr1 (@ltf_pV2 R _ _ two0 ltr01) ltr1n.
pose c := P half.
have c0 : 0 < c := real_power_strictly_positive p half0.
have half_c : c <= half.
  have h := @real_power_exponent_order_below_one R half 1 p (ltW half0) (ltW half1) ltr01 p1.
  by rewrite (real_power_one_exponent (ltW half0)) in h.
have c_range : 0 < c < 1 by rewrite c0 (le_lt_trans half_c half1).
have scale0 s j : 0 < s -> 0 < scale s j by move=> s0; exact: mulr_gt0 (exprn_gt0 j half0) s0.
have scale_le s j : 0 < s -> scale s j <= s.
  move=> s0.
  have h := @ler_wpM2r R s (ltW s0) _ _ (exprn_ile1 j (ltW half0) (ltW half1)).
  by rewrite mul1r in h.
have scale_power s j : 0 < s -> P (scale s j) = c^+j*P s.
  move=> s0.
  rewrite (@real_power_product R _ s p (exprn_ge0 j (ltW half0)) (ltW s0)).
  congr (_*P s).
  rewrite -(@real_power_natural_exponent R half j (ltW half0))
    (@real_power_positive_base_iterate R half j%:R p half0) mulrC
    -(@real_power_positive_base_iterate R half p j%:R half0).
  exact: real_power_natural_exponent (ltW c0).
have step s j : scale s j = 2*scale s j.+1.
  by rewrite (exprS half j) !mulrA mulfV ?gt_eqF // mul1r.
have denom0 : 0 < 1-c by rewrite subr_gt0 (andP c_range).2.
have inv_bound : 1 <= 2*(1-c).
  have half_complement : 1-half = half by field.
  have lower : half <= 1-c by rewrite -{1}half_complement lerD2l lerN2.
  by have bound := @ler_wpM2l R 2 (ler0n R 2) _ _ lower; rewrite mulfV ?gt_eqF in bound.
have limits s : exists v : X, 0 < s < r ->
    forall j, N (f (scale s j)-v) <= 2*Gamma*P (scale s j).
  case: (pselect (0 < s < r))=> s_range; last by exists 0; move=> /s_range.
  have /andP[s0 sr] := s_range.
  have range j : 0 < scale s j < r by rewrite (@scale0 s j s0) (le_lt_trans (@scale_le s j s0) sr).
  pose u j := f (scale s j).
  pose A := Gamma*P s.
  have A0 : 0 <= A := mulr_ge0 Gamma0 (real_power_nonnegative _ _).
  have increment j : N (u j.+1-u j) <= c^+j*A.
    have between : scale s j.+1 <= scale s j <= 2*scale s j.+1.
      rewrite (step s j) lexx andbT.
      have h := @ler_wpM2r R (scale s j.+1) (ltW (@scale0 s j.+1 s0)) _ _ (ler1n R 2).
      by rewrite mul1r in h.
    have h := adjacent _ _ (range j.+1) (range j) between.
    have power_le := @real_power_monotone R (scale s j.+1) (scale s j) p
      (ltW (@scale0 s j.+1 s0)) (andP between).1 p0.
    rewrite /u; apply: le_trans h _.
    have hcap := @ler_wpM2l R Gamma Gamma0 _ _ power_le.
    rewrite (@scale_power s j s0) in hcap.
    by rewrite /A mulrCA.
  have [v limit] := @norm_geometric_increments_converge R Y N hN complete u c A c_range A0 increment.
  exists v=> _ j.
  have bound := @norm_geometric_increments_limit_error R Y N hN u v c A c_range A0 increment limit j.
  rewrite (real_seminorm_subtract hN.1) /u in bound.
  apply: le_trans bound _; rewrite ler_pdivrMr // (@scale_power s j s0).
  have regroup : 2*Gamma*(c^+j*P s)*(1-c) = (c^+j*A)*(2*(1-c)) by rewrite /A; ring.
  rewrite regroup -[leLHS]mulr1.
  exact: (@ler_wpM2l R _ (mulr_ge0 (exprn_ge0 j (ltW c0)) A0) _ _ inv_bound).
have [L hL] := choice limits.
have same s t : 0 < s < r -> 0 < t < r -> s <= t <= 2*s -> L s = L t.
  move=> sr tr /andP[st ts].
  have [s0 s_lt] := andP sr.
  have [t0 t_lt] := andP tr.
  apply: (@real_norm_distance_separates R Y N hN (L s) (L t)).
  change (N (L s-L t) = 0).
  apply/eqP; rewrite eq_le (real_seminorm_nonnegative hN.1) andbT leNgt.
  apply/negP=> distance0.
  pose A := Gamma*(3*P s+2*P t).
  have A0 : 0 <= A by rewrite /A mulr_ge0 ?addr_ge0 ?mulr_ge0 ?ler0n ?real_power_nonnegative.
  have [j small] := @geometric_contraction_small R c A (N (L s-L t)) c_range A0 distance0.
  have range a n : 0 < a < r -> 0 < scale a n < r.
    by move=> /andP[a0 ar]; rewrite (@scale0 a n a0) (le_lt_trans (@scale_le a n a0) ar).
  have between : scale s j <= scale t j <= 2*scale s j.
    have hj := exprn_gt0 j half0.
    by rewrite andbC mulrCA !ler_pM2l // st ts.
  have bound := adjacent _ _ (range _ _ sr) (range _ _ tr) between.
  have telescope (x y z : Y) : (x-y)+(y-z)=x-z by rewrite addrA subrK.
  have order : L s-L t = (L s-f (scale s j))+(f (scale s j)-f (scale t j))+(f (scale t j)-L t).
    by rewrite !telescope.
  have first := hL s sr j.
  have last := hL t tr j.
  have left := le_trans (real_seminorm_triangle hN.1 (L s-f (scale s j)) (f (scale s j)-f (scale t j)))
    (lerD (lexx _) bound).
  have h := le_trans (real_seminorm_triangle hN.1
      ((L s-f (scale s j))+(f (scale s j)-f (scale t j))) (f (scale t j)-L t))
    (lerD left last).
  rewrite -order (real_seminorm_subtract hN.1 (L s) (f (scale s j))) in h.
  have total := le_trans h (lerD (lerD first (lexx _)) (lexx _)).
  have combine : 2*Gamma*P (scale s j)+Gamma*P (scale s j)+2*Gamma*P (scale t j) = c^+j*A.
    rewrite (@scale_power s j s0) (@scale_power t j t0) /A; ring.
  by rewrite combine in total; move: (lt_le_trans small total); rewrite ltxx.
have independent s t : 0 < s < r -> 0 < t < r -> s <= t -> L s = L t.
  move=> sr tr; have [s0 s_lt] := andP sr.
  have [t0 t_lt] := andP tr.
  move=> st.
  have crosses : exists j, t <= (2:R)^+j*s.
    have [j hj] := @geometric_powers_unbounded R 2 (t/s) (ltr1n R 2).
    exists j; apply: ltW.
    by move: hj; rewrite ltr_pdivrMr.
  have [j reach first] := ex_minnP crosses.
  have below k : (k < j)%N -> (2:R)^+k*s < t.
    move=> kj; rewrite ltNge; apply/negP=> h; by move: (first k h); rewrite leqNgt kj.
  have chain k : (k < j)%N -> L s = L ((2:R)^+k*s).
    elim: k=> [|k ih] kj; first by rewrite expr0 mul1r.
    have kj' := ltnW kj.
    have u0 : 0 < (2:R)^+k*s := mulr_gt0 (exprn_gt0 k two0) s0.
    have u_lt := lt_trans (below k kj') t_lt.
    have v0 : 0 < (2:R)^+k.+1*s := mulr_gt0 (exprn_gt0 k.+1 two0) s0.
    have v_lt := lt_trans (below k.+1 kj) t_lt.
    rewrite (ih kj'); apply: same; [by rewrite u0 u_lt|by rewrite v0 v_lt|].
    rewrite (exprS (2:R) k) -mulrA lexx andbT.
    by rewrite -[leLHS]mul1r ler_pM2r // ler1n.
  case: j reach first below chain=> [|j] reach first below chain.
  - rewrite expr0 mul1r in reach; by rewrite (le_anti (andb_true_intro (conj st reach))).
  have jj := ltnSn j.
  have u0 : 0 < (2:R)^+j*s := mulr_gt0 (exprn_gt0 j two0) s0.
  have u_lt := lt_trans (below j jj) t_lt.
  rewrite (chain j jj); apply: same=> //; first by rewrite u0 u_lt.
  rewrite (ltW (below j jj)) /=.
  by rewrite (exprS (2:R) j) -mulrA in reach.
have ref : 0 < r/2 < r.
  apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
  by rewrite ltr_pdivrMr ?ltr0n // -[ltLHS]mulr1 ltr_pM2l // ltr1n.
exists (L (r/2))=> s sr.
have equal : L s = L (r/2).
  case: (leP s (r/2))=> h; first exact: independent sr ref h.
  by symmetry; apply: independent ref sr (ltW h).
have h := hL s sr 0%N.
by rewrite expr0 mul1r equal in h.
Qed.

End DecayJetRadiusLimits.
