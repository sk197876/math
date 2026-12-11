(** Federer (1969), 4.2.25, p. 421: limits of arcs, lower
    semicontinuity of N and finite decompositions.  Supporting file.

    For the extension of (d) "to the general case by use of 4.2.19,
    2.10.21 and the preceding paragraph" this file provides:
      (1) arcs (f_i, L_i) with values in a compact convex set K and
          L_i <= Lambda have a limit arc (f, L) along an ultrafilter F,
          with f_i#[0, L_i](phi) tending to f#[0, L](phi) for every
          test form phi (2.10.21, p. 182, and 4.1.14, p. 371);
      (2) if S_i in I_1(R^n) converges weakly to T along F and N(S_i)
          is bounded, then M(S_i), M(dS_i) have limits mu, nu with
          M(T) <= mu, M(dT) <= nu (4.1.7, p. 358);
      (3) an indecomposable T with T = Q + sum_(k<J) u_k and
          N(Q) + sum_k N(u_k) <= N(T) equals Q or one of the u_k
          (4.2.25, p. 420, the definition of indecomposability);
      (4) the sum of those arcs of a family whose currents R satisfy
          N(R) <= eps < 1 has small values on every test form, by the
          estimate script-F_K(R) <= c N(R)^2 of the preceding
          paragraph (4.2.25, p. 421, case m = 1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  LipschitzUP LipschitzBasic CurrentSpaces CurrentBoundary
  CurrentPointEvaluation CurrentSupportGeometry CurrentMassSealed
  CurrentMassBasic NormalCurrentsUP FlatCurrentsUP FlatCurrentFinite
  CurrentFlatNorm CurrentFlatFormSeminormLaws CurrentFlatDualSeminormSealed
  CurrentFlatDualSeminormBasic RectifiableCurrentApproximationUP
  IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions IntegralFlatSizeUP IntegralFlatSizeSealed
  IntegralFlatSizeComparison RealPower
  IndecomposableCurrentStatement IndecomposableCurrentNormalMass
  IndecomposableCurrentRetraction IndecomposableCurrentArithmetic
  IndecomposableCurrentObservation IndecomposableCurrentConsequence
  IndecomposableCurveSegment IndecomposableCurvePath
  IndecomposableCurveMerge IndecomposableCurveFlatBound
  IndecomposableCurveApproximation IndecomposableCurveUltrafilter.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [indecomposable_big_pad]: a sum over a finite sequence
    s equals the sum over k < J of the members of s padded by a term
    of value 0, if s has at most J members; supporting the finite sums
    of 4.2.25, p. 421. *)
Lemma indecomposable_big_pad (V : Type) (idx : V) (op : Monoid.law idx)
    (A : Type) (x0 : A) (G : A -> V) (s : seq A) (J : nat) :
  G x0 = idx -> (size s <= J)%N ->
  \big[op/idx]_(c <- s) G c = \big[op/idx]_(k < J) G (nth x0 s k).
Proof.
move=> h0 hJ.
rewrite (big_nth x0) big_mkord.
rewrite (big_ord_widen J (fun k => G (nth x0 s k)) hJ).
rewrite big_mkcond /=; apply: eq_bigr=> k _.
by case: ltnP=> // hk; rewrite nth_default ?h0.
Qed.

Section IndecomposableCurveLimit.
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
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation nm p T := (@indecomposable_normal_mass R h2 n p T).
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

(** Source for [indecomposable_curve_action_big]: (sum_i T_i)(phi) =
    sum_i T_i(phi), Federer 4.1.7, p. 356. *)
Lemma indecomposable_curve_action_big (I : Type) (r : seq I) (Pr : pred I)
    (G : I -> C 1%N) (phi : DT) :
  action (\sum_(i <- r | Pr i) G i) phi =
    \sum_(i <- r | Pr i) action (G i) phi.
Proof.
change (current_point_evaluation phi (\sum_(i <- r | Pr i) G i) =
  \sum_(i <- r | Pr i) current_point_evaluation phi (G i)).
exact: linear_sum.
Qed.

(** Source for [indecomposable_curve_action_sub]: (A - B)(phi) =
    A(phi) - B(phi), Federer 4.1.7, p. 356. *)
Lemma indecomposable_curve_action_sub (A B : C 1%N) (phi : DT) :
  action (A - B) phi = action A phi - action B phi.
Proof.
change (current_point_evaluation phi (A - B) =
  current_point_evaluation phi A - current_point_evaluation phi B).
exact: linearB.
Qed.

(** Source for [indecomposable_curve_action_zero]: 0(phi) = 0, Federer
    4.1.7, p. 356. *)
Lemma indecomposable_curve_action_zero (phi : DT) : action 0 phi = 0.
Proof.
change (current_point_evaluation phi 0 = 0).
exact: linear0.
Qed.

(** Source for [indecomposable_arc_extend]: f#[0, L] = f#[0, L'] for an
    arc (f, L) and L <= L', f being constant on {t : t >= L}, Federer
    4.1.11, p. 365, and 4.1.14, p. 371. *)
Lemma indecomposable_arc_extend (c : arc) (L : R) :
  is_arc c -> c.2 <= L -> path c.1 0 c.2 = path c.1 0 L.
Proof.
move=> [_ hL _ hb] hcL.
rewrite -(@indecomposable_path_add R h2 n c.1 0 c.2 L).
rewrite (@indecomposable_path_constant R h2 n c.1 1 c.2 L hcL hL) ?addr0 //.
by move=> t /andP [ht _]; exact: hb.
Qed.

(** Source for [indecomposable_arc_limit]: arcs (f_i, L_i) with values
    in a compact convex set K and L_i <= Lambda have a limit arc
    (f, L) along an ultrafilter F: L_i tends to L, f takes values in K,
    and f_i#[0, L_i](phi) tends to f#[0, L](phi) for every test form
    phi, Federer 2.10.21, p. 182, with 4.1.14, p. 371 (the homotopy
    estimate of IndecomposableCurveFlatBound.v). *)
Lemma indecomposable_arc_limit (F : set_system nat) (K : Index)
    (u : nat -> arc) (Lam : R) :
  UltraFilter F -> is_inner_convex (smooth_compact_carrier K) ->
  (forall i, arc_in (smooth_compact_carrier K) (u i)) ->
  (forall i, (u i).2 <= Lam) ->
  exists c : arc, [/\ arc_in (smooth_compact_carrier K) c, c.2 <= Lam,
    ulim F (fun i => (u i).2) c.2 &
    forall phi : DT, ulim F (fun i => action (path (u i).1 0 (u i).2) phi)
      (action (path c.1 0 c.2) phi)].
Proof.
move=> hU hK hu hLam.
have hP : ProperFilter F := @ultra_proper nat F hU.
have hF : Filter F := @filter_filter nat F hP.
have hu0 i : 0 <= (u i).2 by have [[h0 _ _ _] _] := hu i.
have hLam0 : 0 <= Lam := le_trans (hu0 0%N) (hLam 0%N).
have [L hL] : exists L, ulim F (fun i => (u i).2) L.
  apply: (@indecomposable_ulim_exists R F _ Lam hU)=> i.
  by rewrite ger0_norm.
have hpt t : exists y : X, smooth_compact_carrier K y /\
    forall e, 0 < e -> F [set i | NX ((u i).1 t - y) < e].
  apply: (@indecomposable_ulim_point R n F (smooth_compact_carrier K)
    (fun i => (u i).1 t) hU (smooth_compact_is_compact K)).
  by move=> i; have [_ h] := hu i; exact: h.
have [f hf] := choice hpt.
have hfK t : smooth_compact_carrier K (f t) by have [h _] := hf t.
have hfc t e : 0 < e -> F [set i | NX ((u i).1 t - f t) < e].
  by have [_ h] := hf t; exact: h.
have hLip i s t : NX ((u i).1 s - (u i).1 t) <= `|s - t|.
  by have [[_ [_ h] _ _] _] := hu i; have := h s t; rewrite mul1r.
have hfL s t : NX (f s - f t) <= `|s - t|.
  exact: (@indecomposable_ulim_lipschitz R n F (fun i => (u i).1) f hP
    hLip hfc).
have hc0 : ulim F (fun _ => 0) 0 := indecomposable_ulim_const 0 hF.
have hcL : ulim F (fun _ => Lam) Lam := indecomposable_ulim_const Lam hF.
have hL0 : 0 <= L.
  apply: (indecomposable_ulim_le hP hc0 hL).
  by apply: filterS filterT=> i _ /=; exact: hu0.
have hLLam : L <= Lam.
  apply: (indecomposable_ulim_le hP hL hcL).
  by apply: filterS filterT=> i _ /=; exact: hLam.
have hfa t : t <= 0 -> f t = f 0.
  move=> ht.
  apply: (@indecomposable_ulim_point_eq R n F (fun i => (u i).1) f t 0 hP
    (hfc t) (hfc 0)).
  move=> e he; apply: filterS filterT=> i _ /=.
  have [[_ _ ha _] _] := hu i.
  by rewrite (ha t ht) subrr inner_norm0.
have hfb t : L <= t -> f t = f L.
  move=> ht; case: (ltrP L t)=> hLt; last first.
    by have -> : t = L by apply: le_anti; rewrite hLt ht.
  apply: (@indecomposable_ulim_point_eq R n F (fun i => (u i).1) f t L hP
    (hfc t) (hfc L)).
  move=> e he.
  have hm : 0 < Num.min e (t - L) by rewrite lt_min he subr_gt0.
  apply: filterS (hL _ hm)=> i /=.
  rewrite lt_min=> /andP [h1 h3].
  have [[_ _ _ hb] _] := hu i.
  have hti : (u i).2 <= t.
    by move: h3; rewrite ltr_norml=> /andP [_ h4]; lra.
  rewrite (hb t hti).
  exact: le_lt_trans (hLip i _ _) h1.
have hpf : plip f 1.
  by split; [exact: ler01 | move=> s t; rewrite mul1r; exact: hfL].
have hc : is_arc (f, L) by split.
have hcK : arc_in (smooth_compact_carrier K) (f, L) by split.
exists (f, L); split=> // phi e he.
have hFl : 0 <= Flat K phi := real_seminorm_nonnegative
  (@current_flat_test_is_seminorm R h2 n 1%N Full hFull K) phi.
pose B := (Lam + 2) * (Flat K phi + 1).
have hB : 0 < B by apply: mulr_gt0; lra.
have hd : 0 < e / B by apply: divr_gt0.
apply: filterS (@indecomposable_ulim_uniform R n F (fun i => (u i).1) f
  0 Lam hF hLip hfL hfc (e / B) hd)=> i /= hi.
have [hui hiK] := hu i.
have e1 : path (u i).1 0 (u i).2 = path (u i).1 0 Lam :=
  indecomposable_arc_extend hui (hLam i).
have e2 : path f 0 L = path f 0 Lam := indecomposable_arc_extend hc hLLam.
rewrite e1 e2.
have [_ hpu _ _] := hui.
have hKfg t : 0 <= t <= Lam ->
    smooth_compact_carrier K (f t) /\ smooth_compact_carrier K ((u i).1 t).
  by move=> _; split; [exact: hfK | exact: hiK].
have hdist t : 0 <= t <= Lam -> NX ((u i).1 t - f t) <= e / B.
  by move=> ht; apply: ltW; exact: hi.
have hb := @indecomposable_path_test_bound R h2 n K f (u i).1 0 Lam (e / B)
  phi hK hLam0 (ltW hd) hpf hpu hKfg hdist.
apply: le_lt_trans hb _.
rewrite subr0.
have h1 : e / B * (Lam + 2) * Flat K phi <
    e / B * (Lam + 2) * (Flat K phi + 1).
  rewrite ltr_pM2l ?ltrDl ?ltr01 //.
  by apply: mulr_gt0=> //; lra.
apply: lt_le_trans h1 _.
by rewrite -mulrA divfK ?gt_eqF.
Qed.

(** Source for [indecomposable_ulim_split]: if S_i in I_1(R^n)
    converges weakly to T in I_1(R^n) along an ultrafilter F and
    N(S_i) <= B, then M(S_i) and M(dS_i) have limits mu and nu along F
    with M(T) <= mu and M(dT) <= nu, the lower semicontinuity of M,
    Federer 4.1.7, p. 358. *)
Lemma indecomposable_ulim_split (F : set_system nat) (S : nat -> C 1%N)
    (T : C 1%N) (B : R) :
  UltraFilter F ->
  (forall phi : DT, ulim F (fun i => action (S i) phi) (action T phi)) ->
  (forall i, integral 1%N (S i)) -> integral 1%N T ->
  (forall i, nm 1%N (S i) <= B) ->
  exists mu nu : R, [/\ ulim F (fun i => fine (M 1%N (S i))) mu,
    ulim F (fun i => fine (M 0%N (bd 0%N (S i)))) nu,
    fine (M 1%N T) <= mu & fine (M 0%N (bd 0%N T)) <= nu].
Proof.
move=> hU hS hSI hT hB.
have hP : ProperFilter F := @ultra_proper nat F hU.
have hF : Filter F := @filter_filter nat F hP.
have hbI (A : C 1%N) : integral 1%N A -> integral 0%N (bd 0%N A).
  by case=> K hK; exists K; exact: integral_current_boundary_supported.
have hM0 i : 0 <= fine (M 1%N (S i)).
  by apply: fine_ge0; exact: current_mass_nonnegative.
have hb0 i : 0 <= fine (M 0%N (bd 0%N (S i))).
  by apply: fine_ge0; exact: current_mass_nonnegative.
have hsp i := indecomposable_normal_mass_split (hSI i).
have [mu hmu] : exists mu, ulim F (fun i => fine (M 1%N (S i))) mu.
  apply: (@indecomposable_ulim_exists R F _ B hU)=> i.
  by rewrite ger0_norm //; have := hB i; rewrite hsp; have := hb0 i; lra.
have [nu hnu] : exists nu, ulim F (fun i => fine (M 0%N (bd 0%N (S i)))) nu.
  apply: (@indecomposable_ulim_exists R F _ B hU)=> i.
  by rewrite ger0_norm //; have := hB i; rewrite hsp; have := hM0 i; lra.
exists mu, nu; split=> //.
- rewrite -lee_fin -(indecomposable_mass_real hT).
  apply: (@indecomposable_ulim_mass R n h2 1%N F S T _ mu hP hS _ hmu)=> i.
  by rewrite /= -(indecomposable_mass_real (hSI i)).
- rewrite -lee_fin -(indecomposable_mass_real (hbI _ hT)).
  apply: (@indecomposable_ulim_mass R n h2 0%N F (fun i => bd 0%N (S i))
    (bd 0%N T) _ nu hP _ _ hnu).
    exact: (@indecomposable_ulim_boundary R n h2 0%N F S T hF hS).
  by move=> i; rewrite /= -(indecomposable_mass_real (hbI _ (hSI i))).
Qed.

(** Source for [indecomposable_ulim_normal_mass]: under the hypotheses
    of [indecomposable_ulim_split], N(S_i) has a limit beta along F
    with N(T) <= beta, Federer 4.1.7, p. 358. *)
Lemma indecomposable_ulim_normal_mass (F : set_system nat)
    (S : nat -> C 1%N) (T : C 1%N) (B : R) :
  UltraFilter F ->
  (forall phi : DT, ulim F (fun i => action (S i) phi) (action T phi)) ->
  (forall i, integral 1%N (S i)) -> integral 1%N T ->
  (forall i, nm 1%N (S i) <= B) ->
  exists beta : R, ulim F (fun i => nm 1%N (S i)) beta /\ nm 1%N T <= beta.
Proof.
move=> hU hS hSI hT hB.
have hF : Filter F := @filter_filter nat F (@ultra_proper nat F hU).
have [mu [nu [hmu hnu h1 h3]]] := indecomposable_ulim_split hU hS hSI hT hB.
exists (mu + nu); split.
  move=> e he; apply: filterS (indecomposable_ulim_add hF hmu hnu he).
  by move=> i /=; rewrite (indecomposable_normal_mass_split (hSI i)).
by rewrite (indecomposable_normal_mass_split hT); lra.
Qed.

(** Source for [indecomposable_ord_sum_normal_mass]: sum_(k<J) u_k
    belongs to I_1(R^n) and N(sum_k u_k) <= sum_k N(u_k) for u_k in
    I_1(R^n), Federer 4.1.24, p. 381, and 4.1.7, p. 358. *)
Lemma indecomposable_ord_sum_normal_mass (J : nat) (u : nat -> C 1%N) :
  (forall k, integral 1%N (u k)) ->
  integral 1%N (\sum_(k < J) u k) /\
  nm 1%N (\sum_(k < J) u k) <= \sum_(k < J) nm 1%N (u k).
Proof.
move=> hu; elim: J=> [|J [ih1 ih2]].
  rewrite !big_ord0 indecomposable_normal_mass_zero_real; split=> //.
  exact: indecomposable_integral_zero.
rewrite !big_ord_recr /=; split; first exact: indecomposable_integral_add.
apply: le_trans (indecomposable_normal_mass_add_real ih1 (hu J)) _.
by rewrite lerD2r.
Qed.

(** Source for [indecomposable_finite_parts]: if T is indecomposable,
    T != 0, T = Q + sum_(k<J) u_k with Q, u_k in I_1(R^n) and
    N(Q) + sum_k N(u_k) <= N(T), then T = Q or T = u_k for some k < J,
    Federer 4.2.25, p. 420 (definition of indecomposability). *)
Lemma indecomposable_finite_parts (T Q : C 1%N) (u : nat -> C 1%N)
    (J : nat) :
  is_indecomposable_current T -> T <> 0 -> integral 1%N Q ->
  (forall k, integral 1%N (u k)) -> T = Q + \sum_(k < J) u k ->
  nm 1%N Q + \sum_(k < J) nm 1%N (u k) <= nm 1%N T ->
  T = Q \/ exists2 k, (k < J)%N & T = u k.
Proof.
move=> [hT hNo] hT0 hQ hu.
elim: J=> [|J ih] he hle.
  by left; rewrite he big_ord0 addr0.
move: he hle; rewrite !big_ord_recr /= => he hle.
have [hsum hsumle] := indecomposable_ord_sum_normal_mass J hu.
case: (pselect (u J = 0))=> [hz|hnz].
  have he' : T = Q + \sum_(k < J) u k by rewrite he hz addr0.
  have hle' : nm 1%N Q + \sum_(k < J) nm 1%N (u k) <= nm 1%N T.
    by move: hle; rewrite hz indecomposable_normal_mass_zero_real addr0.
  case: (ih he' hle')=> [->|[k hk ->]]; first by left.
  by right; exists k=> //; exact: ltnW.
case: (pselect (T - u J = 0))=> [he0|hne0].
  by right; exists J=> //; exact: subr0_eq he0.
exfalso; apply: hNo; exists (u J).
have hD : T - u J = Q + \sum_(k < J) u k by rewrite he addrA addrK.
have hle2 : nm 1%N (u J) + nm 1%N (T - u J) <= nm 1%N T.
  rewrite hD.
  have := indecomposable_normal_mass_add_real hQ hsum.
  lra.
have [_ e] := indecomposable_part_of_le hT (hu J) hle2.
by split; [exact: hu | exact: hnz | exact: hne0 | exact: e].
Qed.

(** Source for [indecomposable_big_arc]: the arcs (f, L) with
    N(f#[0, L]) > eps, Federer 4.2.25, p. 421.  Definition. *)
Definition indecomposable_big_arc (eps : R) (c : arc) : bool :=
  eps < nm 1%N (path c.1 0 c.2).

(** Source for [indecomposable_arcs_length_ge0]: sum_c L_c >= 0 for
    arcs (f_c, L_c), Federer 4.2.25, p. 421. *)
Lemma indecomposable_arcs_length_ge0 (s : seq arc) :
  arcs s -> 0 <= \sum_(c <- s) c.2.
Proof.
elim: s=> [|c s ih] /=; first by rewrite big_nil.
move=> [[h0 _ _ _] hs]; rewrite big_cons.
by apply: addr_ge0=> //; exact: ih.
Qed.

(** Source for [indecomposable_nth_filter_length]: the length of a
    member of a subfamily of arcs, padded by an arc of length 0, is at
    most the total length, Federer 4.2.25, p. 421. *)
Lemma indecomposable_nth_filter_length (s : seq arc) (Pr : pred arc)
    (d0 : arc) (k : nat) :
  arcs s -> d0.2 = 0 ->
  (nth d0 [seq c <- s | Pr c] k).2 <= \sum_(c <- s) c.2.
Proof.
move=> hs hd; elim: s k hs=> [|c s ih] k /=.
  by move=> _; rewrite nth_nil big_nil hd.
move=> [hc hs]; have [h0 _ _ _] := hc.
have hS := indecomposable_arcs_length_ge0 hs.
rewrite big_cons.
case: (Pr c)=> /=; last by have := ih k hs; lra.
case: k=> [|k] /=; first by lra.
by have := ih k hs; lra.
Qed.

(** Source for [indecomposable_arcs_in_nth]: the members of a
    subfamily of arcs with values in A, padded by such an arc, are
    arcs with values in A, Federer 4.2.25, p. 421. *)
Lemma indecomposable_arcs_in_nth (A : set X) (s : seq arc) (Pr : pred arc)
    (d0 : arc) (k : nat) :
  arcs_in A s -> arc_in A d0 -> arc_in A (nth d0 [seq c <- s | Pr c] k).
Proof.
move=> hs hd; elim: s k hs=> [|c s ih] k /=.
  by move=> _; rewrite nth_nil.
move=> [hc hs]; case: (Pr c)=> /=; last exact: ih.
by case: k=> [|k] //=; exact: ih.
Qed.

(** Source for [indecomposable_arcs_sum_integral]: a sum of currents
    f_c#[0, L_c] of arcs belongs to I_1(R^n), and N of the sum is at
    most the sum of the N(f_c#[0, L_c]), Federer 4.1.24, p. 381, and
    4.1.7, p. 358. *)
Lemma indecomposable_arcs_sum_integral (s : seq arc) (Pr : pred arc) :
  arcs s ->
  integral 1%N (\sum_(c <- s | Pr c) path c.1 0 c.2) /\
  nm 1%N (\sum_(c <- s | Pr c) path c.1 0 c.2) <=
    \sum_(c <- s | Pr c) nm 1%N (path c.1 0 c.2).
Proof.
elim: s=> [|c s ih] /=.
  rewrite !big_nil indecomposable_normal_mass_zero_real; split=> //.
  exact: indecomposable_integral_zero.
move=> [hc hs]; have [_ hL _ _] := hc.
have hI := @indecomposable_path_integral R h2 n c.1 1 0 c.2 hL.
have [ih1 ih2] := ih hs.
rewrite !big_cons; case: (Pr c); last by split.
split; first exact: indecomposable_integral_add.
apply: le_trans (indecomposable_normal_mass_add_real hI ih1) _.
by rewrite lerD2l.
Qed.

(** Source for [indecomposable_arcs_normal_mass]: sum_c N(f_c#[0, L_c])
    is the real number sum_c N(f_c#[0, L_c]) for arcs, the currents
    belonging to I_1(R^n), Federer 4.1.24, p. 381. *)
Lemma indecomposable_arcs_normal_mass (s : seq arc) :
  arcs s ->
  (\sum_(c <- s) N 1%N (path c.1 0 c.2))%E =
    (\sum_(c <- s) nm 1%N (path c.1 0 c.2))%:E.
Proof.
elim: s=> [|c s ih]; first by rewrite !big_nil.
case=> hc hs; have [_ hL _ _] := hc.
have hI := @indecomposable_path_integral R h2 n c.1 1 0 c.2 hL.
rewrite !big_cons (ih hs) (indecomposable_normal_mass_real hI).
by rewrite EFinD.
Qed.

(** Source for [indecomposable_sum_split]: a sum over a family splits
    into the sums over a subfamily and over its complement; supporting
    4.2.25, p. 421. *)
Lemma indecomposable_sum_split (V : zmodType) (s : seq arc) (Pr : pred arc)
    (G : arc -> V) :
  \sum_(c <- s) G c = \sum_(c <- s | Pr c) G c + \sum_(c <- s | ~~ Pr c) G c.
Proof. by rewrite (bigID Pr). Qed.

(** Source for [indecomposable_filter_sum_le]: a subsum of nonnegative
    terms is at most the whole sum; supporting 4.2.25, p. 421. *)
Lemma indecomposable_filter_sum_le (s : seq arc) (Pr : pred arc)
    (G : arc -> R) :
  (forall c, 0 <= G c) -> \sum_(c <- s | Pr c) G c <= \sum_(c <- s) G c.
Proof.
move=> hG; rewrite [X in _ <= X](bigID Pr) /= lerDl.
by apply: sumr_ge0=> c _; exact: hG.
Qed.

(** Source for [indecomposable_nth_filter_le]: a nonnegative term of a
    subfamily, padded by a term of value 0, is at most the subsum;
    supporting 4.2.25, p. 421. *)
Lemma indecomposable_nth_filter_le (s : seq arc) (Pr : pred arc)
    (d0 : arc) (G : arc -> R) (k : nat) :
  (forall c, 0 <= G c) -> G d0 = 0 ->
  G (nth d0 [seq c <- s | Pr c] k) <= \sum_(c <- s | Pr c) G c.
Proof.
move=> hG hd; rewrite -big_filter.
elim: [seq c <- s | Pr c] k=> [|c t ih] [|k] /=;
  rewrite ?nth_nil ?big_nil ?hd //.
- rewrite big_cons lerDl.
  by apply: sumr_ge0=> c' _; exact: hG.
- rewrite big_cons; apply: le_trans (ih k) _.
  by rewrite lerDr.
Qed.

(** Source for [indecomposable_count_big]: (number of arcs with
    N(f#[0, L]) > eps) eps <= sum of their N(f#[0, L]), Federer
    4.2.25, p. 421. *)
Lemma indecomposable_count_big (s : seq arc) (eps : R) :
  (size [seq c <- s | indecomposable_big_arc eps c])%:R * eps <=
    \sum_(c <- s | indecomposable_big_arc eps c) nm 1%N (path c.1 0 c.2).
Proof.
elim: s=> [|c s ih] /=; first by rewrite big_nil mul0r.
rewrite big_cons; case hb: (indecomposable_big_arc eps c)=> //=.
move: hb; rewrite /indecomposable_big_arc=> hb.
rewrite mulrS mulrDl mul1r.
by have := ltW hb; lra.
Qed.

(** Source for [indecomposable_small_arcs]: if K is convex, 0 <= eps
    < 1 and the arcs of s take values in K, then the sum S of those
    f#[0, L] with N(f#[0, L]) <= eps satisfies
      |S(phi)| <= c eps (sum of their N(f#[0, L])) F_K(phi),
    from script-F_K(R) <= c N(R)^2 for R in I_(1,K)(R^n) with
    N(R) < 1, Federer 4.2.25, p. 421 (the observation, case m = 1),
    and 4.1.24, p. 382. *)
Lemma indecomposable_small_arcs (K : Index)
    (hConvex : is_inner_convex (smooth_compact_carrier K))
    (hNe : smooth_compact_carrier K !=set0) (eps : R) (s : seq arc)
    (phi : DT) :
  0 <= eps -> eps < 1 -> arcs_in (smooth_compact_carrier K) s ->
  `|action (\sum_(c <- s | ~~ indecomposable_big_arc eps c)
      path c.1 0 c.2) phi| <=
    cst 1%N * eps *
      (\sum_(c <- s | ~~ indecomposable_big_arc eps c)
        nm 1%N (path c.1 0 c.2)) * Flat K phi.
Proof.
move=> he0 he1.
have hFl : 0 <= Flat K phi := real_seminorm_nonnegative
  (@current_flat_test_is_seminorm R h2 n 1%N Full hFull K) phi.
have hc0 : 0 <= cst 1%N.
  rewrite /indecomposable_observation_constant; apply: mulr_ge0=> //.
  exact: exprn_ge0 (@indecomposable_constant_ge0 R n 1%N).
have hpe : real_power eps (1%:R)^-1 = eps.
  by rewrite mulr1n invr1 real_power_one_exponent.
rewrite indecomposable_curve_action_big.
elim: s=> [|c s ih] /=.
  by rewrite !big_nil normr0 mulr0 mul0r.
move=> [hc hs]; rewrite !big_cons.
case hb: (indecomposable_big_arc eps c)=> /=; first exact: ih.
have hle : nm 1%N (path c.1 0 c.2) <= eps.
  by move: hb; rewrite /indecomposable_big_arc leNgt=> ->.
have hnm0 : 0 <= nm 1%N (path c.1 0 c.2) :=
  indecomposable_normal_mass_ge0 _.
have hI := @indecomposable_path_in_integral R h2 n K hConvex hNe c hc.
have hIF := indecomposable_integral_flat_of hI.
have h1 := indecomposable_size_test_bound hIF phi.
have hlt : nm 1%N (path c.1 0 c.2) < 1 by lra.
have h3 := @indecomposable_observation_one R h2 n K hConvex hNe _ hIF hI hlt.
have h4 := @indecomposable_power_eps R 0%N _ _ hnm0 hle.
rewrite hpe in h4.
apply: le_trans (ler_normD _ _) _.
have h5 : `|action (path c.1 0 c.2) phi| <=
    cst 1%N * eps * nm 1%N (path c.1 0 c.2) * Flat K phi.
  apply: le_trans h1 _; apply: ler_wpM2r=> //.
  apply: le_trans h3 _.
  rewrite -mulrA; apply: ler_wpM2l=> //.
  by rewrite [eps * _]mulrC.
have h6 := ih hs.
rewrite mulrDr mulrDl.
exact: lerD h5 h6.
Qed.
End IndecomposableCurveLimit.
