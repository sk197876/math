(** Federer (1969), 4.2.25, p. 421: every indecomposable T != 0 in
    I_1(R^n) equals f#[0, L] for an arc (f, L) with L = M(T).
    Supporting file for (d).

    Federer extends (d) from P_1(R^n) "to the general case by use of
    4.2.19, 2.10.21 and the preceding paragraph".  The argument
    formalised here runs as follows.  Choose a closed ball K with
    spt T c Int K, a test form phi with T(phi) != 0, and eps in (0, 1)
    with c eps (N(T) + 1) F_K(phi) < |T(phi)|, c being the constant of
    the preceding paragraph for m = 1.  By 4.2.19, in the form of
    4.2.21, p. 418, there are P_i in P_1(R^n) with
    |(P_i - T)(psi)| <= F_K(psi)/(i + 1) and N(P_i) <= N(T) + 1/(i + 1),
    and by the case of P_1(R^n) each P_i is a sum of currents of arcs
    with values in K whose lengths add up to M(P_i) and whose normal
    masses add up to at most N(P_i).  At most J of these arcs have
    N > eps, J independent of i; they converge, along an ultrafilter F
    (in place of the subsequences of 2.10.21, p. 182), to arcs
    (f_k, L_k), k < J.  The remaining arcs add up to tail currents of
    I_(1,K)(R^n) which converge weakly to Q = T - sum_k f_k#[0, L_k];
    by the preceding paragraph their values at phi are at most
    c eps (N(T) + 1) F_K(phi) < |T(phi)|, so Q != T.  The lower
    semicontinuity of N gives N(Q) + sum_k N(f_k#[0, L_k]) <= N(T), so
    the indecomposability of T forces T = f_k#[0, L_k] for some k.
    Then M(T) <= L_k <= lim M(P_i) <= M(T). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  LipschitzUP LipschitzBasic CurrentSpaces CurrentBoundary
  CurrentEvaluation CurrentPointEvaluation CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic NormalCurrentsUP FlatCurrentsUP
  FlatCurrentFinite CurrentFlatNorm CurrentFlatFormSeminormLaws
  CurrentFlatDualSeminormSealed CurrentFlatDualSeminormBasic
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions IntegralFlatSizeUP IntegralFlatSizeSealed
  IntegralFlatSizeComparison RealPower
  BoundaryRectifiabilityLocalReplacement BoundaryRectifiabilityApproximation
  IntegralClosureBall
  IndecomposableCurrentStatement IndecomposableCurrentNormalMass
  IndecomposableCurrentRetraction IndecomposableCurrentArithmetic
  IndecomposableCurrentObservation IndecomposableCurrentConsequence
  IndecomposableCurveSegment IndecomposableCurvePath
  IndecomposableCurveMerge IndecomposableCurveFlatBound
  IndecomposableCurveApproximation IndecomposableCurveUltrafilter
  IndecomposableCurveLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurveRepresentation.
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
Local Notation DT := (@current_test_space R h2 n Full hFull 1%N).
Local Notation action := (@current_value R h2 n Full hFull 1%N).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation nm p T := (@indecomposable_normal_mass R h2 n p T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation Flat K := (@current_flat_test_seminorm R h2 n 1%N Full
  hFull K).
Local Notation cst d := (@indecomposable_observation_constant R n d).
Local Notation path := (@indecomposable_path R h2 n).
Local Notation plip := (@indecomposable_path_lipschitz R n).
Local Notation arc := ((R -> X) * R)%type.
Local Notation is_arc := (@indecomposable_arc R n).
Local Notation arcs := (@indecomposable_arcs R n).
Local Notation arc_in := (@indecomposable_arc_in R n).
Local Notation arcs_in := (@indecomposable_arcs_in R n).
Local Notation ulim := (@indecomposable_ulim R).
Local Notation big eps := (@indecomposable_big_arc R h2 n eps).

(** Source for [indecomposable_curve_representation]: Federer 4.2.25,
    p. 421, (d) "extended to the general case by use of 4.2.19, 2.10.21
    and the preceding paragraph": every indecomposable T != 0 in
    I_1(R^n) equals f#[0, L] for some f : R -> R^n with Lip(f) <= 1,
    constant on {t : t <= 0} and on {t : t >= L}, where L = M(T). *)
Lemma indecomposable_curve_representation (T : C 1%N) :
  is_indecomposable_current T -> T <> 0 ->
  exists c : arc, [/\ is_arc c, T = path c.1 0 c.2 & M 1%N T = c.2%:E].
Proof.
move=> hInd hT0.
have hT := hInd.1.
have [K0 hK0] := hT.
have hsptT : spt 1%N T `<=` smooth_compact_carrier K0 :=
  rectifiable_current_support hK0.1.
have [r [hr0 [hK0r _]]] := integral_closure_common_ball K0 K0.
pose K := @closed_ball_index R n 0 (r + 1).
have hK : is_inner_convex (smooth_compact_carrier K) :=
  @integral_closure_ball_convex R n 0 (r + 1).
have hK00 : smooth_compact_carrier K 0.
  by change (NX (0 - 0) <= r + 1); rewrite subrr inner_norm0; lra.
have hNe : smooth_compact_carrier K !=set0 by exists 0.
have hInt x : spt 1%N T x ->
    norm_domain_interior NX (smooth_compact_carrier K) x.
  move=> hx; apply: closed_ball_index_interior.
  have := hK0r x (hsptT x hx).
  change (NX (x - 0) <= r -> NX x + 1 <= r + 1).
  by rewrite subr0=> h; lra.
have [P [s hPs]] := indecomposable_approximation_sequence hK hNe hT hInt.
have [phi0 hphi0] : exists phi0 : DT, action T phi0 != 0.
  apply: contrapT=> hno; apply: hT0.
  apply: current_values_extensional=> phi.
  rewrite indecomposable_curve_action_zero.
  have [//|h] := eqVneq (action T phi) 0.
  by case: hno; exists phi.
have hFl (phi : DT) : 0 <= Flat K phi := real_seminorm_nonnegative
  (@current_flat_test_is_seminorm R h2 n 1%N Full hFull K) phi.
have hc1 : 0 <= cst 1%N.
  rewrite /indecomposable_observation_constant; apply: mulr_ge0=> //.
  exact: exprn_ge0 (@indecomposable_constant_ge0 R n 1%N).
have hnmT : 0 <= nm 1%N T := indecomposable_normal_mass_ge0 _.
have [eps [heps heps1 hepsB]] : exists eps : R, [/\ 0 < eps, eps < 1 &
    cst 1%N * eps * (nm 1%N T + 1) * Flat K phi0 < `|action T phi0|].
  pose b := cst 1%N * (nm 1%N T + 1) * Flat K phi0.
  have hb : 0 <= b.
    by apply: mulr_ge0; [apply: mulr_ge0=> //; lra | exact: hFl].
  pose a := `|action T phi0|.
  have ha : 0 < a by rewrite normr_gt0.
  have hD : 0 < b + a + 1 by lra.
  exists (a / (b + a + 1)); split.
  - exact: divr_gt0.
  - by rewrite ltr_pdivrMr // mul1r; lra.
  - have -> : cst 1%N * (a / (b + a + 1)) * (nm 1%N T + 1) * Flat K phi0 =
        a / (b + a + 1) * b.
      by rewrite /b (mulrC (cst 1%N)) -!mulrA.
    by rewrite mulrAC ltr_pdivrMr // ltr_pM2l //; lra.
have [J hJ] : exists J : nat, (nm 1%N T + 1) / eps < J%:R.
  by eexists; exact: truncnS_gt.
have [F [hU hFN]] := indecomposable_free_ultrafilter.
have hP : ProperFilter F := @ultra_proper nat F hU.
have hF : Filter F := @filter_filter nat F hP.
have hinv0 : ulim F (fun i => (i.+1%:R : R)^-1) 0 :=
  @indecomposable_ulim_inverse R F hF hFN.
(* the approximating currents P i and their arcs s i *)
have hfam i : indecomposable_arc_family_in (smooth_compact_carrier K) (P i)
    (s i) by have [_ _ h] := hPs i.
have hsin i : arcs_in (smooth_compact_carrier K) (s i).
  by have [h _ _ _] := hfam i.
have harcs i : arcs (s i) := indecomposable_arcs_in_arcs (hsin i).
have hPsum i : P i = \sum_(c <- s i) path c.1 0 c.2.
  by have [_ h _ _] := hfam i.
have hPI i : integral 1%N (P i).
  have [h _] := indecomposable_arcs_sum_integral h2 xpredT (harcs i).
  by rewrite hPsum.
have hPnm i : nm 1%N (P i) <= nm 1%N T + (i.+1%:R)^-1.
  have [_ h _] := hPs i.
  move: h; rewrite (indecomposable_normal_mass_real (hPI i)).
  by rewrite (indecomposable_normal_mass_real hT) -EFinD lee_fin.
have hinv i : (i.+1%:R : R)^-1 <= 1.
  by rewrite invf_le1 ?ltr0n // ler1n.
have hPL i : nm 1%N (P i) <= nm 1%N T + 1.
  by apply: le_trans (hPnm i) _; rewrite lerD2l; exact: hinv.
have hsum i : \sum_(c <- s i) nm 1%N (path c.1 0 c.2) <= nm 1%N (P i).
  have [_ _ _ h] := hfam i.
  move: h; rewrite (indecomposable_arcs_normal_mass h2 (harcs i)).
  by rewrite (indecomposable_normal_mass_real (hPI i)) lee_fin.
have hlen i : fine (M 1%N (P i)) = \sum_(c <- s i) c.2.
  by have [_ _ h _] := hfam i; rewrite h.
have hMP i : fine (M 1%N (P i)) <= nm 1%N (P i).
  rewrite (indecomposable_normal_mass_split (hPI i)) lerDl.
  by apply: fine_ge0; exact: current_mass_nonnegative.
have hPT (phi : DT) : ulim F (fun i => action (P i) phi) (action T phi).
  apply: (@indecomposable_ulim_squeeze R F (fun i => action (P i) phi)
    (fun i => (i.+1%:R)^-1) (action T phi) (Flat K phi) hF (hFl phi)
    hinv0)=> i.
  have [h _ _] := hPs i.
  by rewrite -indecomposable_curve_action_sub; exact: h.
(* the arcs with N > eps, padded to J members *)
have hG : forall c : arc, 0 <= nm 1%N (path c.1 0 c.2) :=
  fun c => indecomposable_normal_mass_ge0 _.
have hsmall i : \sum_(c <- s i | ~~ big eps c) nm 1%N (path c.1 0 c.2) <=
    \sum_(c <- s i) nm 1%N (path c.1 0 c.2) :=
  indecomposable_filter_sum_le _ _ hG.
have hlarge i : \sum_(c <- s i | big eps c) nm 1%N (path c.1 0 c.2) <=
    \sum_(c <- s i) nm 1%N (path c.1 0 c.2) :=
  indecomposable_filter_sum_le _ _ hG.
have hsize i : (size [seq c <- s i | big eps c] <= J)%N.
  have h1 := indecomposable_count_big h2 (s i) eps.
  have h4 : (size [seq c <- s i | big eps c])%:R <= (nm 1%N T + 1) / eps.
    rewrite ler_pdivlMr //.
    apply: le_trans h1 _; apply: le_trans (hlarge i) _.
    by apply: le_trans (hsum i) _; exact: hPL.
  have h5 := le_lt_trans h4 hJ.
  by rewrite ltr_nat in h5; exact: ltnW.
pose d0 : arc := (fun _ => 0, 0).
have hd02 : d0.2 = 0 by [].
have hd0p : plip d0.1 1.
  split; first exact: ler01.
  by move=> x y /=; rewrite subrr inner_norm0 mul1r normr_ge0.
have hd0 : arc_in (smooth_compact_carrier K) d0.
  by split; first by split.
have hpd0 : path d0.1 0 d0.2 = 0 := @indecomposable_path_point R h2 n _ _.
have hGd0 : nm 1%N (path d0.1 0 d0.2) = 0.
  by rewrite hpd0 indecomposable_normal_mass_zero_real.
pose u i k := nth d0 [seq c <- s i | big eps c] k.
have hui i k : arc_in (smooth_compact_carrier K) (u i k) :=
  indecomposable_arcs_in_nth (big eps) k (hsin i) hd0.
have hpI i k : integral 1%N (path (u i k).1 0 (u i k).2).
  have [[_ hL _ _] _] := hui i k.
  exact: (@indecomposable_path_integral R h2 n _ 1 0 _ hL).
have hlenk i k : (u i k).2 <= fine (M 1%N (P i)).
  rewrite hlen.
  exact: (indecomposable_nth_filter_length (big eps) k (harcs i) hd02).
have hlenL i k : (u i k).2 <= nm 1%N T + 1.
  apply: le_trans (hlenk i k) _; apply: le_trans (hMP i) _.
  exact: hPL.
have hpnm i k : nm 1%N (path (u i k).1 0 (u i k).2) <= nm 1%N T + 1.
  have h1 := indecomposable_nth_filter_le (s i) (big eps) k hG hGd0.
  apply: le_trans h1 _; apply: le_trans (hlarge i) _.
  by apply: le_trans (hsum i) _; exact: hPL.
(* limits of the arcs u i k along F *)
have hex k : exists c : arc,
    [/\ arc_in (smooth_compact_carrier K) c, c.2 <= nm 1%N T + 1,
      ulim F (fun i => (u i k).2) c.2 &
      forall phi : DT,
        ulim F (fun i => action (path (u i k).1 0 (u i k).2) phi)
          (action (path c.1 0 c.2) phi)].
  exact: (indecomposable_arc_limit h2 hU hK (fun i => hui i k)
    (fun i => hlenL i k)).
have [cs hcs] := choice hex.
have hcsI k : integral 1%N (path (cs k).1 0 (cs k).2).
  have [[[_ hL _ _] _] _ _ _] := hcs k.
  exact: (@indecomposable_path_integral R h2 n _ 1 0 _ hL).
pose Sb i := \sum_(k < J) path (u i k).1 0 (u i k).2.
pose Sc := \sum_(k < J) path (cs k).1 0 (cs k).2.
have hSb (phi : DT) : ulim F (fun i => action (Sb i) phi) (action Sc phi).
  have hk k : (k < J)%N ->
      ulim F (fun i => action (path (u i k).1 0 (u i k).2) phi)
        (action (path (cs k).1 0 (cs k).2) phi).
    by move=> _; have [_ _ _ h] := hcs k; exact: h.
  have h := @indecomposable_ulim_sum R F J _ _ hF hk.
  move=> e he; apply: filterS (h e he)=> i /=.
  by rewrite /Sb /Sc !indecomposable_curve_action_big.
(* the tails *)
pose tl i := \sum_(c <- s i | ~~ big eps c) path c.1 0 c.2.
have hSbpad i :
    \sum_(c <- [seq c <- s i | big eps c]) path c.1 0 c.2 = Sb i.
  by rewrite (@indecomposable_big_pad _ _ _ _ d0
    (fun c : arc => path c.1 0 c.2) _ J hpd0 (hsize i)).
have hPsplit i : P i = Sb i + tl i.
  rewrite hPsum (indecomposable_sum_split _ (big eps)).
  by rewrite -(big_filter (s i) (big eps)) hSbpad.
have htl i : integral 1%N (tl i) /\
    nm 1%N (tl i) <=
      \sum_(c <- s i | ~~ big eps c) nm 1%N (path c.1 0 c.2).
  exact: (indecomposable_arcs_sum_integral h2 (fun c => ~~ big eps c)
    (harcs i)).
have hineq i : \sum_(k < J) nm 1%N (path (u i k).1 0 (u i k).2) +
    nm 1%N (tl i) <= nm 1%N T + (i.+1%:R)^-1.
  have e1 : \sum_(k < J) nm 1%N (path (u i k).1 0 (u i k).2) =
      \sum_(c <- s i | big eps c) nm 1%N (path c.1 0 c.2).
    rewrite -(big_filter (s i) (big eps)).
    by rewrite (@indecomposable_big_pad _ _ _ _ d0
      (fun c : arc => nm 1%N (path c.1 0 c.2)) _ J hGd0 (hsize i)).
  have e2 : \sum_(c <- s i) nm 1%N (path c.1 0 c.2) =
      \sum_(c <- s i | big eps c) nm 1%N (path c.1 0 c.2) +
      \sum_(c <- s i | ~~ big eps c) nm 1%N (path c.1 0 c.2) :=
    indecomposable_sum_split _ _ _.
  have [_ h1] := htl i.
  have h3 := hsum i.
  apply: le_trans _ (hPnm i).
  rewrite e1; lra.
pose Q := T - Sc.
have hQI : integral 1%N Q.
  apply: indecomposable_integral_sub=> //.
  exact: (indecomposable_ord_sum_normal_mass J hcsI).1.
have htlQ (phi : DT) : ulim F (fun i => action (tl i) phi) (action Q phi).
  have h := indecomposable_ulim_sub hF (hPT phi) (hSb phi).
  move=> e he; apply: filterS (h e he)=> i /=.
  have -> : tl i = P i - Sb i by rewrite (hPsplit i) addrC addKr.
  by rewrite /Q !indecomposable_curve_action_sub.
have htlL i : nm 1%N (tl i) <= nm 1%N T + 1.
  have [_ h1] := htl i.
  apply: le_trans h1 _; apply: le_trans (hsmall i) _.
  by apply: le_trans (hsum i) _; exact: hPL.
(* lower semicontinuity of N *)
have hexb k : exists b : R,
    ulim F (fun i => nm 1%N (path (u i k).1 0 (u i k).2)) b /\
    nm 1%N (path (cs k).1 0 (cs k).2) <= b.
  have [_ _ _ hw4] := hcs k.
  exact: (indecomposable_ulim_normal_mass hU hw4 (fun i => hpI i k)
    (hcsI k) (fun i => hpnm i k)).
have [bk hbk] := choice hexb.
have [bQ [hbQ hQb]] := indecomposable_ulim_normal_mass hU htlQ
  (fun i => (htl i).1) hQI htlL.
have hlimR : ulim F (fun i => nm 1%N T + (i.+1%:R)^-1) (nm 1%N T + 0) :=
  indecomposable_ulim_add hF (indecomposable_ulim_const (nm 1%N T) hF) hinv0.
have hlimL : ulim F (fun i => \sum_(k < J) nm 1%N (path (u i k).1 0 (u i k).2)
    + nm 1%N (tl i)) (\sum_(k < J) bk k + bQ).
  apply: (indecomposable_ulim_add hF _ hbQ).
  apply: (@indecomposable_ulim_sum R F J
    (fun k i => nm 1%N (path (u i k).1 0 (u i k).2)) bk hF).
  by move=> k _; have [h _] := hbk k.
have hbsum : \sum_(k < J) bk k + bQ <= nm 1%N T.
  rewrite -[nm 1%N T]addr0.
  apply: (indecomposable_ulim_le hP hlimL hlimR).
  by apply: filterS filterT=> i _ /=; exact: hineq.
have hTsum : T = Q + Sc by rewrite /Q subrK.
have hle : nm 1%N Q + \sum_(k < J) nm 1%N (path (cs k).1 0 (cs k).2) <=
    nm 1%N T.
  have h1 : \sum_(k < J) nm 1%N (path (cs k).1 0 (cs k).2) <=
      \sum_(k < J) bk k.
    by apply: ler_sum=> k _; have [_ h] := hbk k.
  by have := hQb; lra.
case: (indecomposable_finite_parts hInd hT0 hQI hcsI hTsum hle)=>
  [hTQ|[k hk hTk]].
(* T = Q is impossible, by the preceding paragraph *)
  exfalso.
  have hbnd i : `|action (tl i) phi0| <=
      cst 1%N * eps * (nm 1%N T + 1) * Flat K phi0.
    have h1 := indecomposable_small_arcs hK hNe phi0 (ltW heps) heps1
      (hsin i).
    apply: le_trans h1 _.
    apply: ler_wpM2r; first exact: hFl.
    apply: ler_wpM2l; first by apply: mulr_ge0=> //; exact: ltW.
    apply: le_trans (hsmall i) _.
    by apply: le_trans (hsum i) _; exact: hPL.
  have := indecomposable_ulim_abs_le hP (htlQ phi0) hbnd.
  rewrite -hTQ.
  by have := hepsB; lra.
(* T = f_k#[0, L_k] and L_k = M(T) *)
have [muP [nuP [hmuP hnuP hMT hbT]]] :=
  indecomposable_ulim_split hU hPT hPI hT hPL.
have hmunu : muP + nuP <= nm 1%N T.
  have hl : ulim F (fun i => nm 1%N (P i)) (muP + nuP).
    move=> e he; apply: filterS (indecomposable_ulim_add hF hmuP hnuP he).
    by move=> i /=; rewrite (indecomposable_normal_mass_split (hPI i)).
  rewrite -[nm 1%N T]addr0.
  apply: (indecomposable_ulim_le hP hl hlimR).
  by apply: filterS filterT=> i _ /=; exact: hPnm.
have hsplitT := indecomposable_normal_mass_split hT.
have [hck _ hLk _] := hcs k.
have [[hc0 hcL _ _] _] := hck.
have hck2 : (cs k).2 <= muP.
  apply: (indecomposable_ulim_le hP hLk hmuP).
  by apply: filterS filterT=> i _ /=; exact: hlenk.
have hMk : fine (M 1%N T) <= (cs k).2.
  have h := @indecomposable_path_mass R h2 n (cs k).1 1 0 (cs k).2 hcL.
  rewrite -hTk in h.
  move: h; rewrite (indecomposable_mass_real hT) lee_fin mul1r subr0.
  by rewrite ger0_norm.
have he : fine (M 1%N T) = (cs k).2.
  by apply: le_anti; rewrite hMk /=; lra.
exists (cs k); split=> //.
- by have [] := hck.
- by rewrite (indecomposable_mass_real hT) he.
Qed.
End IndecomposableCurveRepresentation.
