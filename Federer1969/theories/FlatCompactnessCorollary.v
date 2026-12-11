(** Federer (1969), 4.2.18, p. 415: corollary of the compactness theorem.
    "Corollary. If T in script-F_(m,K)(R^n), then script-F_K(T) is the
    least number in the set
    {M(T - dS) + M(S): S in script-R_(m+1,K)(R^n),
     T - dS in script-R_(m,K)(R^n)}."
    "Proof. Whenever script-F_K(T) < c < oo the set
    Omega = script-R_(m+1,K)(R^n) n {S: T - dS in script-R_(m,K)(R^n),
            M(T - dS) + M(S) <= c}
    is nonempty and script-F_K compact, because for each Q in Omega the
    set {S - Q: S in Omega} is an script-F_K closed subset of
    I_(m+1,K)(R^n) n {X: N(X) <= 2c},
    and translation by Q is an script-F_K isometry."
    Formal proof.  K is as in 4.2.17.  Put c = script-F_K(T) + 1.  By
    4.1.24, p. 382, there are S_i in Omega with
    M(T - dS_i) + M(S_i) < script-F_K(T) + 1/(i+1).  The currents
    S_i - S_0 belong to I_(m+1,K)(R^n) n {X: N(X) <= 2c}.  By 4.2.17(2),
    in sequential form, a subsequence S_(s i) - S_0 converges in
    script-F_K to some X in this set.  Then S_(s i) converges to
    S = S_0 + X in F_K (4.1.24, p. 382), hence weakly (4.1.12, p. 368),
    and the lower semicontinuity of M (4.1.7, p. 358) yields
    M(T - dS) + M(S) <= script-F_K(T). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentBoundary CurrentPointEvaluation CurrentMassSealed
  CurrentMassBasic CurrentFlatNorm
  NormalCurrentsUP CurrentFlatSequenceLimitUP CurrentFlatSequenceLimits
  CurrentWeakSequenceLimit CurrentWeakLimitOperations
  RectifiableCurrentApproximationUP RectifiableCurrentAlgebra
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralFlatSizeUP
  IntegralFlatSizeSealed IntegralFlatSizeComparison
  IntegralFlatSequenceLimitUP LipschitzUP LipschitzNeighbourhoodRetractUP
  FlatCompactnessStatement FlatCompactnessLimits FlatCompactnessCauchy
  FlatCompactnessTheorem.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatCompactnessCorollary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation Rect p K T :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K T).
Local Notation Weak p u T :=
  (@is_current_weak_sequence_limit R h2 n p Full hFull u T).
Local Notation Size p K T hT :=
  (@IntegralFlatSize.value R h2 n p Full hFull K T hT).
Local Notation Retract K :=
  (@is_metric_lipschitz_neighbourhood_retract R XT Full
    (smooth_compact_carrier K)).

(** Source for [flat_compactness_subBB]: Federer 4.2.18, p. 415, "for
    each Q in Omega the set {S - Q: S in Omega}": supporting identity
    (t - y) - (t - x) = x - y, used with t = T, x = dS, y = dQ. *)
Lemma flat_compactness_subBB (V : zmodType) (t x y : V) :
  t - y - (t - x) = x - y.
Proof. by rewrite opprB addrC subrKA. Qed.

(** Source for [flat_compactness_shift]: Federer 4.2.18, p. 415, "and
    translation by Q is an script-F_K isometry": supporting identity
    (Q + Y) - S = Y - (S - Q). *)
Lemma flat_compactness_shift (V : zmodType) (x y z : V) :
  x + y - z = y - (z - x).
Proof. by rewrite opprB addrA [y + x]addrC. Qed.

(** Source for [flat_compactness_increasing_ge]: Federer 4.2.17, p. 414,
    applied in 4.2.18, p. 415: supporting lemma; a strictly increasing
    sequence s of indices satisfies i <= s i. *)
Lemma flat_compactness_increasing_ge (s : nat -> nat) :
  (forall i, (s i < s i.+1)%N) -> forall i, (i <= s i)%N.
Proof. by move=> hs; elim=> [|i IH] //; exact: (leq_ltn_trans IH (hs i)). Qed.

(** Source for [flat_compactness_weak_sub_left]: Federer 4.1.12, p. 368,
    weak convergence, applied in 4.2.18, p. 415: if S_i converge weakly
    to S, then Q - S_i converge weakly to Q - S. *)
Lemma flat_compactness_weak_sub_left p (u : nat -> C p) (U Q : C p) :
  Weak p u U -> Weak p (fun k => Q - u k) (Q - U).
Proof.
move=> hW phi e he.
have [k hk] := hW phi e he.
exists k=> L hL.
pose E := @current_point_evaluation R h2 n p Full hFull phi.
have h := hk L hL.
change (is_true (`|E (u L) - E U| < e)) in h.
change (is_true (`|E (Q - u L) - E (Q - U)| < e)).
by rewrite !(linB (hom_linear E)) flat_compactness_subBB distrC.
Qed.

(** Source for [flat_compactness_mass_four]: Federer 4.2.18, p. 415,
    "I_(m+1,K)(R^n) n {X: N(X) <= 2c}": supporting inequality in the
    extended reals; if w + x <= c and z + y <= c, then
    x + y + (z + w) <= 2c. *)
Lemma flat_compactness_mass_four (x y z w : \bar R) (c : R) :
  (w + x <= c%:E)%E -> (z + y <= c%:E)%E ->
  (x + y + (z + w) <= (c + c)%:E)%E.
Proof.
move=> ha hb.
have e : (x + y + (z + w) = w + x + (z + y))%E.
  by rewrite addeACA [(y + w)%E]addeC -addeACA [(x + w)%E]addeC.
by rewrite e EFinD; exact: leeD.
Qed.

(** Source for [federer_4_2_18]: Federer 4.2.18, p. 415: "If T in
    script-F_(m,K)(R^n), then script-F_K(T) is the least number in the
    set {M(T - dS) + M(S): S in script-R_(m+1,K)(R^n),
    T - dS in script-R_(m,K)(R^n)}", for K as in 4.2.17. *)
Theorem federer_4_2_18 m : @flat_compactness_4_2_18_statement R h2 n m.
Proof.
move=> K hR T hT.
case: (IntegralFlatSize.laws R h2 n m Full hFull K T hT)=> ha0 hlow happ.
split; last first.
  by move=> S hS hTS; apply: hlow=> //; rewrite subrK.
have hseq : forall i : nat, exists S : C m.+1,
    [/\ Rect m.+1 K S, Rect m K (T - bd m S) &
      (M m (T - bd m S) + M m.+1 S <
        (Size m K T hT + (i.+1%:R)^-1)%:E)%E].
  move=> i.
  have hi : (0 : R) < (i.+1%:R)^-1 by rewrite invr_gt0 ltr0Sn.
  have [A [S [hA [hS [eT hM]]]]] := happ _ hi.
  have eA : T - bd m S = A by rewrite eT addrK.
  by exists S; rewrite eA; split.
have [S hSp] := choice hseq.
have hSi : forall i, [/\ Rect m.+1 K (S i), Rect m K (T - bd m (S i)),
    (M m (T - bd m (S i)) + M m.+1 (S i) <= (Size m K T hT + 1)%:E)%E,
    (M m (T - bd m (S i)) < +oo)%E & (M m.+1 (S i) < +oo)%E].
  move=> i; have [hS hA hM] := hSp i.
  have hi1 : (i.+1%:R : R)^-1 <= 1 by rewrite invf_le1 ?ltr0Sn // ler1n.
  have hle : (M m (T - bd m (S i)) + M m.+1 (S i) <=
      (Size m K T hT + 1)%:E)%E.
    apply: ltW; apply: lt_le_trans hM _.
    by rewrite lee_fin lerD2l.
  have hfin := le_lt_trans hle (ltry (Size m K T hT + 1)).
  split=> //.
    exact: (le_lt_trans (leeDl _ (current_mass_nonnegative (S i))) hfin).
  exact: (le_lt_trans
    (leeDr _ (current_mass_nonnegative (T - bd m (S i)))) hfin).
pose c := Size m K T hT + 1.
have hX : forall i, Integral m.+1 K (S i - S 0%N) /\
    (N m.+1 (S i - S 0%N) <= (c + c)%:E)%E.
  move=> i.
  have [hS hA hM hAf hSf] := hSi i.
  have [hS0 hA0 hM0 hAf0 hSf0] := hSi 0%N.
  have eB : bd m (S i - S 0%N) = (T - bd m (S 0%N)) - (T - bd m (S i)).
    rewrite (linB (hom_linear (@current_boundary R h2 n m Full hFull))).
    by rewrite flat_compactness_subBB.
  split.
    split; first exact: (flat_compactness_rect_sub hS hS0).
    by rewrite eB; exact: (flat_compactness_rect_sub hA0 hA).
  have eN : N m.+1 (S i - S 0%N) =
      (M m.+1 (S i - S 0%N)%R + M m (bd m (S i - S 0%N)%R))%E by [].
  rewrite eN eB.
  apply: le_trans (leeD
    (@flat_compactness_mass_sub R h2 n m.+1 (S i) (S 0%N) hSf0)
    (@flat_compactness_mass_sub R h2 n m (T - bd m (S 0%N)) (T - bd m (S i))
      hAf)) _.
  exact: (flat_compactness_mass_four hM hM0).
have hc0 : 0 <= c + c.
  by apply: addr_ge0; apply: addr_ge0=> //; exact: ler01.
have [s [Y [hs [hYI hYN] hlim]]] :=
  @federer_4_2_17_2_sequence R h2 n m.+1 K (c + c) hR hc0
    (fun i => S i - S 0%N) hX.
have [hYR hYB] := hYI.
have [hS0 hA0 _ _ _] := hSi 0%N.
have hRS : Rect m.+1 K (S 0%N + Y) := rectifiable_current_add hS0 hYR.
have eTB : T - bd m (S 0%N + Y) = (T - bd m (S 0%N)) - bd m Y.
  rewrite (linD (hom_linear (@current_boundary R h2 n m Full hFull))).
  by rewrite opprD addrA.
have hRB : Rect m K (T - bd m (S 0%N + Y)).
  by rewrite eTB; exact: (flat_compactness_rect_sub hA0 hYB).
have hFlim : @is_current_flat_sequence_limit R h2 n m.+1 Full hFull K
    (fun i => S (s i)) (S 0%N + Y).
  move=> e he.
  have [N0 hN0] := hlim e he.
  exists N0=> i hi.
  have [hD hDe] := hN0 i hi.
  have hle := @ordinary_flat_le_integral_flat_size R h2 n m.+1 Full hFull K
    _ _ hD (IntegralFlatSize.laws R h2 n m.+1 Full hFull K _ hD).
  rewrite /= (flat_compactness_shift (S 0%N) Y (S (s i))).
  apply: le_lt_trans hle _.
  by rewrite lte_fin.
have hW : Weak m.+1 (fun i => S (s i)) (S 0%N + Y) :=
  current_flat_sequence_limit_weak hFlim.
have hWB := current_weak_limit_boundary hW.
have hWA := @flat_compactness_weak_sub_left m _ _ T hWB.
have hup : (M m (T - bd m (S 0%N + Y)%R) + M m.+1 (S 0%N + Y)%R <=
    (Size m K T hT)%:E)%E.
  apply: (@flat_compactness_mass_sum_lower R h2 n m m.+1
    (fun i => T - bd m (S (s i))) (fun i => S (s i)) _ _ _ hWA hW).
  move=> d hd.
  have [N0 hN0] := flat_compactness_inverse_small hd.
  exists N0=> i hi.
  have [_ _ hlt] := hSp (s i).
  apply: ltW; apply: lt_le_trans hlt _.
  rewrite lee_fin lerD2l; apply: ltW.
  exact: (hN0 _ (leq_trans hi (flat_compactness_increasing_ge hs i))).
have hlo : ((Size m K T hT)%:E <=
    M m (T - bd m (S 0%N + Y)%R) + M m.+1 (S 0%N + Y)%R)%E.
  by apply: hlow=> //; rewrite subrK.
exists (S 0%N + Y); split=> //.
by apply: le_anti; rewrite hup hlo.
Qed.

End FlatCompactnessCorollary.
