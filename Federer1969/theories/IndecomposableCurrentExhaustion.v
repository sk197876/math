(** Federer (1969), 4.2.25, p. 420: an exhaustion procedure for the
    decomposition into indecomposable currents.  Supporting file.

    Federer states "It may be shown that for every T in I_m(R^n)
    there exists a sequence of indecomposable currents T_i ..." and
    gives no proof.  The proof formalised here begins with the
    following exhaustion.  Let K be compact, T in I_(m,K)(R^n), and G
    a class of currents containing 0.  Call Q a part of W if Q is in
    I_m(R^n) and N(W) = N(Q) + N(W - Q).  Set W_0 = T; choose a part
    Q_k of W_k in I_(m,K)(R^n) belonging to G with N(Q) <= 2 N(Q_k) for
    every such part Q of W_k; set W_(k+1) = W_k - Q_k.  Then
      N(T) = sum_(i<k) N(Q_i) + N(W_k),
    the currents W_k converge in mass, with their boundaries, to some
    V in I_(m,K)(R^n) (4.1.24, p. 382: the completeness of
    R_(m,K)(R^n) under M, file RectifiableCurrentMassSequenceLimit.v,
    applied to W_k and to their boundaries), V is a part of every W_k,
    T - V = sum_i Q_i, and V has no nonzero part in I_(m,K)(R^n)
    belonging to G: such a part Q would be a part of every W_k, whence
    N(Q) <= 2 N(Q_k) for every k, contradicting sum_k N(Q_k) <= N(T).
    If V = 0, then N(T) = sum_i N(Q_i). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet CurrentSpaces
  CurrentBoundary CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentSliceFlatLength CurrentVariationSubadditive
  ScalarRectangleBoxDensity NormalCurrentsUP CurrentNormalMass
  CurrentWeakSequenceLimit CurrentWeakSequenceLinear
  CurrentWeakLimitOperations CurrentMassConvergenceUP CurrentMassCauchyTails
  RectifiableCurrentMassSequenceLimit ExtendedRealBounds NonnegativeSum
  NonnegativeSumContinuity RectifiableCurrentApproximationUP
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentAlgebra
  IntegralCurrentNegate IndecomposableCurrentStatement
  IndecomposableCurrentNormalMass IndecomposableCurrentObservation
  IndecomposableCurrentConsequence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurrentExhaustion.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation Weak p u T :=
  (@is_current_weak_sequence_limit R h2 n p Full hFull u T).
Local Notation nm p T := (@indecomposable_normal_mass R h2 n p T).
Local Notation part T Q := (@indecomposable_part R h2 n _ T Q).

(** Source for [indecomposable_series_eq]: if f >= 0, the partial sums
    are at most t and approach t, then sum_i f(i) = t in the sense of
    2.1.1(3), p. 52; supporting 4.2.25, p. 420. *)
Lemma indecomposable_series_eq (f : nat -> R) (t : R) :
  (forall i, 0 <= f i) -> (forall k, \sum_(i < k) f i <= t) ->
  (forall d, 0 < d -> exists k, t - d < \sum_(i < k) f i) ->
  nonnegative_sum setT (fun i => (f i)%:E) = t%:E.
Proof.
move=> hf hup happ.
have hmono : forall a b, (a <= b)%N ->
    [set i | (i < a)%N] `<=` [set i | (i < b)%N].
  by move=> a b hab i /= hi; exact: leq_trans hi hab.
have hcover : forall i, setT i -> exists k, [set i | (i < k)%N] i.
  by move=> i _; exists i.+1=> /=.
have hsup := @nonnegative_sum_increasing_supremum R nat setT
  (fun k => [set i | (i < k)%N]) (fun i => (f i)%:E) hmono
  (fun _ _ _ => I) hcover.
have hle : (nonnegative_sum setT (fun i => (f i)%:E) <= t%:E)%E.
  rewrite hsup; apply: extended_real_sup_least=> y [k ->].
  by rewrite indecomposable_prefix_sum // lee_fin.
have h0 := nonnegative_sum_nonnegative setT (fun i => (f i)%:E).
have hfin : nonnegative_sum setT (fun i => (f i)%:E) =
    (fine (nonnegative_sum setT (fun i => (f i)%:E)))%:E.
  by rewrite fineK // ge0_fin_numE //; exact: le_lt_trans hle (ltry _).
apply/eqP; rewrite eq_le hle /= hfin lee_fin leNgt; apply/negP=> hlt.
set s := fine _ in hfin hlt.
have hts : 0 < t - s by rewrite subr_gt0.
have [k hk] := happ (t - s) hts.
have hpk : ((\sum_(i < k) f i)%:E <=
    nonnegative_sum setT (fun i => (f i)%:E))%E.
  rewrite -(indecomposable_prefix_sum hf k).
  exact: nonnegative_sum_subset.
by move: hpk; rewrite hfin lee_fin; lra.
Qed.

(** Source for [indecomposable_pick]: the choice of Q_k in the
    exhaustion of 4.2.25, p. 420: a part Q of W in I_(m,K)(R^n)
    belonging to G with N(Q') <= 2 N(Q) for every such part Q' of W;
    it exists by the least upper bound property of R (the set of
    numbers N(Q') is bounded by N(W) and contains N(0) = 0). *)
Lemma indecomposable_pick p (K : Index) (G : C p -> Prop) (W : C p) :
  G 0 -> Integral p K W ->
  exists Q : C p, [/\ Integral p K Q, part W Q, G Q &
    forall Q', Integral p K Q' -> part W Q' -> G Q' ->
      nm p Q' <= 2 * nm p Q].
Proof.
move=> hG0 hWK.
have hW := indecomposable_integral_supported hWK.
pose E := [set r : R | exists Q : C p,
  [/\ Integral p K Q, part W Q, G Q & r = nm p Q]].
have hE0 : E 0.
  exists 0; split=> //.
  - exact: integral_current_zero_supported.
  - exact: indecomposable_part_zero.
  - by rewrite indecomposable_normal_mass_zero_real.
have hub : ubound E (nm p W).
  by move=> r [Q [_ hQ _ ->]]; exact: indecomposable_part_le hW hQ.
have hsup : has_sup E by split; [exists 0|exists (nm p W)].
have hE Q' : Integral p K Q' -> part W Q' -> G Q' -> nm p Q' <= sup E.
  by move=> hQ'K hQ' hGQ'; apply: (sup_upper_bound hsup); exists Q'.
case: (lerP (sup E) 0)=> hs.
  exists 0; split=> //.
  - exact: integral_current_zero_supported.
  - exact: indecomposable_part_zero.
  - move=> Q' hQ'K hQ' hGQ'.
    rewrite indecomposable_normal_mass_zero_real mulr0.
    exact: le_trans (hE Q' hQ'K hQ' hGQ') hs.
have hs2 : 0 < sup E / 2 by apply: divr_gt0.
have [r [Q [hQK hQ hGQ ->]] hr] := sup_adherent hs2 hsup.
exists Q; split=> // Q' hQ'K hQ' hGQ'.
have := hE Q' hQ'K hQ' hGQ'.
lra.
Qed.

(** Source for [indecomposable_integral_limit]: if W_k in I_(m,K)(R^n)
    and N(W_(k+1) - W_k) <= t_k - t_(k+1) with t_k >= 0 tending to 0,
    then W_k converges in N and weakly to some V in I_(m,K)(R^n); the
    completeness of R_(m,K)(R^n) under M (4.1.24, p. 382), applied to
    W_k and to their boundaries, and 4.1.7, p. 356, for the limit of
    the boundaries.  Supporting 4.2.25, p. 420. *)
Lemma indecomposable_integral_limit p (K : Index) (W : nat -> C p)
    (t : nat -> R) :
  (forall k, Integral p K (W k)) -> (forall k, 0 <= t k) ->
  (forall k, nm p (W k.+1 - W k) <= t k - t k.+1) ->
  (forall e, 0 < e -> exists k, t k < e) ->
  exists V : C p, [/\ Integral p K V, Weak p W V &
    forall e, 0 < e -> exists l, forall i, (l <= i)%N ->
      nm p (W i - V) < e].
Proof.
move=> hWK ht hstep hsmall.
have hW k := indecomposable_integral_supported (hWK k).
have hD k := indecomposable_integral_sub (hW k.+1) (hW k).
have hM k : (M p (W k.+1 - W k) <= (t k - t k.+1)%:E)%E.
  have hMN : (M p (W k.+1 - W k)%R <= N p (W k.+1 - W k)%R)%E.
    exact: current_mass_le_normal_mass.
  apply: le_trans hMN _.
  by rewrite (indecomposable_normal_mass_real (hD k)) lee_fin.
have hC := current_mass_cauchy_from_tails ht hM hsmall.
have hR k := integral_current_is_rectifiable_supported (hWK k).
have [V [hVR [hVm hVw]]] := rectifiable_current_mass_cauchy_sequence_limit
  hR hC.
case: p W hWK hstep hW hD hM hC hR V hVR hVm hVw=>
  [|j] W hWK hstep hW hD hM hC hR V hVR hVm hVw.
  exists V; split=> // e he.
  have [l hl] := hVm e he.
  exists l=> i hi.
  have hVi := indecomposable_integral_sub (hW i)
    (indecomposable_integral_supported (hVR : Integral 0%N K V)).
  rewrite -lte_fin -(indecomposable_normal_mass_real hVi).
  change ((M 0%N (W i - V) < e%:E)%E).
  by rewrite -current_mass_negate opprB; exact: hl.
have hL := hom_linear (@current_boundary R h2 n j Full hFull).
have hMb k : (M j (bd j (W k.+1) - bd j (W k))%R <= (t k - t k.+1)%:E)%E.
  rewrite -(linB hL).
  have hMN : (M j (bd j (W k.+1 - W k)%R) <= N j.+1 (W k.+1 - W k)%R)%E.
    rewrite current_normal_mass_positive_degree.
    exact: leeDr _ (current_mass_nonnegative _).
  apply: le_trans hMN _.
  by rewrite (indecomposable_normal_mass_real (hD k)) lee_fin.
have hCb := current_mass_cauchy_from_tails ht hMb hsmall.
have hRb k := (hWK k).2.
have [B [hBR [hBm hBw]]] := rectifiable_current_mass_cauchy_sequence_limit
  hRb hCb.
have hbw := current_weak_limit_boundary hVw.
have eB := current_weak_sequence_limit_unique hBw hbw.
have hVK : Integral j.+1 K V by split=> //; rewrite -eB.
exists V; split=> // e he.
have he2 : 0 < e / 2 by apply: divr_gt0.
have [l1 hl1] := hVm (e / 2) he2.
have [l2 hl2] := hBm (e / 2) he2.
exists (maxn l1 l2)=> i hi.
have hVi := indecomposable_integral_sub (hW i)
  (indecomposable_integral_supported hVK).
have hbVi : integral j (bd j (W i - V)).
  by case: hVi=> K' hK'; exists K'; exact: integral_current_boundary_supported.
have h1 := hl1 i (leq_trans (leq_maxl _ _) hi).
have h2' := hl2 i (leq_trans (leq_maxr _ _) hi).
rewrite -current_mass_negate opprB in h1.
rewrite eB -current_mass_negate opprB -(linB hL) in h2'.
rewrite (indecomposable_mass_real hVi) lte_fin in h1.
rewrite (indecomposable_mass_real hbVi) lte_fin in h2'.
rewrite (indecomposable_normal_mass_split hVi).
lra.
Qed.
(** Source for [indecomposable_exhaustion]: the exhaustion described
    in the file header, a step of the proof of "It may be shown that
    for every T in I_m(R_n) there exists a sequence of indecomposable
    currents T_i in I_m(R^n) such that T = sum T_i and
    N(T) = sum N(T_i)", Federer 4.2.25, p. 420.  For a class G
    containing 0 and T in I_(m,K)(R^n) it yields Q_i in I_(m,K)(R^n)
    belonging to G and a part V of T in I_(m,K)(R^n) with
    T - V = sum_i Q_i, such that V has no nonzero part in
    I_(m,K)(R^n) belonging to G; if V = 0, then N(T) = sum_i N(Q_i). *)
Theorem indecomposable_exhaustion p (K : Index) (G : C p -> Prop)
    (T : C p) :
  G 0 -> Integral p K T ->
  exists (u : nat -> C p) (V : C p),
  [/\ forall i, Integral p K (u i) /\ G (u i),
    Integral p K V /\ part T V,
    Weak p (fun k => \sum_(i < k) u i) (T - V),
    (forall Q, Integral p K Q -> part V Q -> G Q -> Q = 0) &
    (V = 0 -> N p T = nonnegative_sum setT (fun i => N p (u i)))].
Proof.
move=> hG0 hTK.
have hf0 : forall W : C p, exists Q : C p, Integral p K W ->
    [/\ Integral p K Q, part W Q, G Q &
      forall Q', Integral p K Q' -> part W Q' -> G Q' ->
        nm p Q' <= 2 * nm p Q].
  move=> W; case: (pselect (Integral p K W))=> hW.
    by have [Q hQ] := indecomposable_pick hG0 hW; exists Q.
  by exists 0.
have [f hf] := choice hf0.
pose W : nat -> C p := fix Wf (k : nat) : C p :=
  if k is k'.+1 then Wf k' - f (Wf k') else T.
pose u k := f (W k).
have eW0 : W 0%N = T by [].
have eW k : W k.+1 = W k - u k by [].
have hWK : forall k, Integral p K (W k).
  elim=> [|k ih]; first by rewrite eW0.
  rewrite eW; have [hQK _ _ _] := hf _ ih.
  exact: integral_current_add_supported ih
    (integral_current_negate_supported hQK).
have hsp k := hf _ (hWK k).
have hW k := indecomposable_integral_supported (hWK k).
have huK k : Integral p K (u k) by case: (hsp k).
have hu k := indecomposable_integral_supported (huK k).
have hpu k : part (W k) (u k) by case: (hsp k).
have hGu k : G (u k) by case: (hsp k).
have hstep k : part (W k) (W k.+1).
  by rewrite eW; exact: indecomposable_part_complement (hW k) (hpu k).
have hnmstep k : nm p (W k) = nm p (u k) + nm p (W k.+1).
  have [_ e] := (indecomposable_part_real (u k) (hW k)).1 (hpu k).
  by rewrite eW.
have hsum k : \sum_(i < k) u i = T - W k.
  elim: k=> [|k ih]; first by rewrite big_ord0 eW0 subrr.
  by rewrite big_ord_recr eW /= ih opprB addrA addrAC.
have hnm k : nm p T = \sum_(i < k) nm p (u i) + nm p (W k).
  elim: k=> [|k ih]; first by rewrite big_ord0 add0r eW0.
  by rewrite big_ord_recr /= ih (hnmstep k) addrA.
have hup k : \sum_(i < k) nm p (u i) <= nm p T.
  by rewrite (hnm k) lerDl indecomposable_normal_mass_ge0.
pose E := [set x : R | exists k, x = \sum_(i < k) nm p (u i)].
have hsupE : has_sup E.
  split; first by exists 0, 0%N; rewrite big_ord0.
  by exists (nm p T)=> x [k ->]; exact: hup k.
have hPs k : \sum_(i < k) nm p (u i) <= sup E.
  by apply: (sup_upper_bound hsupE); exists k.
pose t k := sup E - \sum_(i < k) nm p (u i).
have ht k : 0 <= t k by rewrite subr_ge0.
have hts e : 0 < e -> exists k, t k < e.
  move=> he; have [x [k ->] hx] := sup_adherent he hsupE.
  by exists k; rewrite /t; lra.
have htstep k : nm p (W k.+1 - W k) <= t k - t k.+1.
  have -> : W k.+1 - W k = - u k by rewrite eW addrAC subrr add0r.
  rewrite indecomposable_normal_mass_negate_real /t big_ord_recr /=.
  lra.
have [V [hVK hVw hVn]] := indecomposable_integral_limit hWK ht htstep hts.
have hV := indecomposable_integral_supported hVK.
have hWpart k d : part (W k) (W (k + d)%N).
  elim: d=> [|d ih]; first by rewrite addn0; exact: indecomposable_part_self.
  by rewrite addnS; exact: indecomposable_part_trans (hW k) ih (hstep _).
have hWdiff k d :
    nm p (W k - W (k + d)%N) = nm p (W k) - nm p (W (k + d)%N).
  have [_ e] := (indecomposable_part_real _ (hW k)).1 (hWpart k d).
  rewrite e; lra.
have hVpart k : part (W k) V.
  apply: (indecomposable_part_of_le (hW k) hV).
  apply/ler_addgt0Pr=> e he.
  have he2 : 0 < e / 2 by apply: divr_gt0.
  have [l hl] := hVn _ he2.
  have hkl : (k <= maxn k l)%N := leq_maxl k l.
  have hil := hl _ (leq_maxr k l).
  set i := maxn k l in hkl hil.
  have hWiV := indecomposable_integral_sub (hW i) hV.
  have h1 : nm p V <= nm p (W i) + nm p (W i - V).
    have e1 : V = W i + - (W i - V) by rewrite opprB addrC subrK.
    rewrite [X in nm p X <= _]e1 -[X in _ <= _ + X]
      (indecomposable_normal_mass_negate_real (W i - V)).
    apply: indecomposable_normal_mass_add_real (hW i) _.
    exact: indecomposable_integral_negate.
  have h2' : nm p (W k - V) <= nm p (W k - W i) + nm p (W i - V).
    have e2 : W k - V = (W k - W i) + (W i - V) by rewrite addrA subrK.
    rewrite e2; apply: indecomposable_normal_mass_add_real=> //.
    exact: indecomposable_integral_sub (hW k) (hW i).
  have h3 := hWdiff k (i - k)%N.
  rewrite (subnKC hkl) in h3.
  lra.
have hTV : part T V by rewrite -eW0; exact: hVpart 0%N.
have hnoG Q : Integral p K Q -> part V Q -> G Q -> Q = 0.
  move=> hQK hVQ hGQ.
  have hQ := indecomposable_integral_supported hQK.
  apply: contrapT=> hQ0.
  have hQpos := indecomposable_normal_mass_gt0 hQ hQ0.
  have hle k : nm p Q <= 2 * nm p (u k).
    have [_ _ _ hmax] := hsp k.
    apply: hmax hQK _ hGQ.
    exact: indecomposable_part_trans (hW k) (hVpart k) hVQ.
  have hlin k : k%:R * nm p Q <= 2 * \sum_(i < k) nm p (u i).
    elim: k=> [|k ih]; first by rewrite big_ord0 mul0r mulr0.
    rewrite big_ord_recr /= mulrDr -natr1 mulrDl mul1r.
    have := hle k; lra.
  have hx : 0 <= 2 * nm p T / nm p Q.
    apply: divr_ge0; last exact: ltW.
    by apply: mulr_ge0=> //; exact: indecomposable_normal_mass_ge0.
  have hb := archi_boundP hx.
  rewrite ltr_pdivrMr // in hb.
  have hk := hlin (Num.bound (2 * nm p T / nm p Q)).
  have h2T : 2 * \sum_(i < Num.bound (2 * nm p T / nm p Q)) nm p (u i) <=
      2 * nm p T by apply: ler_wpM2l=> //; exact: hup.
  by have := lt_le_trans hb (le_trans hk h2T); rewrite ltxx.
have hWeak : Weak p (fun k => \sum_(i < k) u i) (T - V).
  have hc : Weak p (fun _ => T) T.
    by move=> phi e he; exists 0%N=> L _; rewrite subrr normr0.
  have h := current_weak_sequence_limit_linear (-1) hVw hc.
  have e1 : (fun k => \sum_(i < k) u i) = (fun i => -1 *: W i + T).
    by apply: funext=> k; rewrite hsum scaleN1r addrC.
  have e2 : T - V = -1 *: V + T by rewrite scaleN1r addrC.
  by rewrite e1 e2.
have hser : V = 0 -> N p T = nonnegative_sum setT (fun i => N p (u i)).
  move=> hV0.
  have eN : (fun i => N p (u i)) = (fun i => (nm p (u i))%:E).
    by apply: funext=> i; exact: indecomposable_normal_mass_real (hu i).
  rewrite eN (indecomposable_normal_mass_real (hW 0%N)) eW0.
  symmetry; apply: indecomposable_series_eq=> //.
    by move=> i; exact: indecomposable_normal_mass_ge0.
  move=> d hd; have [l hl] := hVn d hd.
  exists l; have := hl l (leqnn l); rewrite hV0 subr0.
  have := hnm l; lra.
by exists u, V; split.
Qed.
End IndecomposableCurrentExhaustion.
