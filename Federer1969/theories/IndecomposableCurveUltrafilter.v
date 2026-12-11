(** Federer (1969), 4.2.25, p. 421: limits along an ultrafilter, for
    the passage from P_1(R^n) to I_1(R^n).  Supporting file.

    The extension of (d) "to the general case by use of 4.2.19, 2.10.21
    and the preceding paragraph" selects limits of bounded sequences of
    numbers, of points of a compact set and of curves with Lipschitz
    constant 1.  Instead of repeated subsequences, all limits are taken
    along one ultrafilter F on {0, 1, 2, ...} containing the sets
    {i : i >= N} (2.1.1, p. 51; the ultrafilter lemma).  This file
    proves:
      (1) bounded real sequences, and sequences in a compact set, have
          limits along F, which are unique, additive and monotone;
      (2) pointwise limits along F of maps g_i : R -> R^n with
          Lip(g_i) <= 1 have Lipschitz constant 1, and the convergence
          is uniform on every interval [a, b] (2.10.21, p. 182, in the
          library form [lipschitz_pointwise_compact_uniform]);
      (3) if S_i(phi) converges to S(phi) along F for every test form
          phi and M(S_i) <= a_i, with limit alpha along F, then
          M(S) <= alpha, and dS_i(phi) converges to dS(phi)
          (lower semicontinuity of M, 4.1.7, p. 358). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct RealMetricBackground
  LipschitzUP LipschitzCompactConvergence FlatCompactnessFilters
  SmoothCompactSet CurrentSpaces CurrentTestExteriorDerivative
  CurrentBoundary CurrentMassSealed
  CurrentMassBasic ExtendedSupremumUP CurrentGlobalComassSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurveUltrafilter.
Variable R : realType.

(** Source for [indecomposable_ulim]: p is the limit of u along F,
    2.1.1, p. 51, as used for the limits of 4.2.25, p. 421.
    Definition. *)
Definition indecomposable_ulim (F : set_system nat) (u : nat -> R) (p : R) :
    Prop :=
  forall e : R, 0 < e -> F [set i | `|u i - p| < e].

Local Notation ulim := indecomposable_ulim.

(** Source for [indecomposable_free_ultrafilter]: an ultrafilter on
    {0, 1, 2, ...} containing every {i : i >= N}, by the ultrafilter
    lemma (2.1.1, p. 51), used in 4.2.25, p. 421. *)
Lemma indecomposable_free_ultrafilter :
  exists F : set_system nat, UltraFilter F /\
    forall N, F [set i | (N <= i)%N].
Proof.
have [G [hG hsub]] := @ultraFilterLemma nat \oo _.
by exists G; split=> // N; apply: hsub; exists N.
Qed.

(** Source for [indecomposable_ulim_exists]: a bounded real sequence
    has a limit along an ultrafilter, [-B, B] being compact (2.10.21,
    p. 182); used in 4.2.25, p. 421. *)
Lemma indecomposable_ulim_exists (F : set_system nat) (u : nat -> R)
    (B : R) :
  UltraFilter F -> (forall i, `|u i| <= B) -> exists p, ulim F u p.
Proof.
move=> hU hB.
have hP : ProperFilter F := @ultra_proper nat F hU.
apply: (@ultrafilter_real_bounded_limit R nat F u B hU).
by apply: filterS filterT=> i _; exact: hB.
Qed.

(** Source for [indecomposable_ulim_le]: limits along F preserve
    inequalities holding on a member of F, 2.1.1, p. 51; used in
    4.2.25, p. 421. *)
Lemma indecomposable_ulim_le (F : set_system nat) (u v : nat -> R)
    (p q : R) :
  ProperFilter F -> ulim F u p -> ulim F v q ->
  F [set i | u i <= v i] -> p <= q.
Proof.
move=> hP hu hv huv.
case: (lerP p q)=> // hqp; exfalso.
have he : 0 < (p - q) / 2 by apply: divr_gt0; lra.
have [i [[h1 h2] h3]] := filter_ex (filterI (filterI (hu _ he) (hv _ he))
  huv).
move: h1 h2 h3=> /= h1 h2 h3.
move: h1; rewrite ltr_norml=> /andP [h1 _].
move: h2; rewrite ltr_norml=> /andP [_ h2].
lra.
Qed.

(** Source for [indecomposable_ulim_unique]: the limit along a proper
    filter is unique, 2.1.1, p. 51. *)
Lemma indecomposable_ulim_unique (F : set_system nat) (u : nat -> R)
    (p q : R) :
  ProperFilter F -> ulim F u p -> ulim F u q -> p = q.
Proof.
move=> hP hp hq; apply/eqP; rewrite eq_le.
apply/andP; split.
  apply: (indecomposable_ulim_le hP hp hq).
  by apply: filterS filterT=> i _ /=.
apply: (indecomposable_ulim_le hP hq hp).
by apply: filterS filterT=> i _ /=.
Qed.

(** Source for [indecomposable_ulim_const]: a constant sequence
    converges to its value, 2.1.1, p. 51. *)
Lemma indecomposable_ulim_const (F : set_system nat) (c : R) :
  Filter F -> ulim F (fun _ => c) c.
Proof.
by move=> hF e he; apply: filterS filterT=> i _ /=; rewrite subrr normr0.
Qed.

(** Source for [indecomposable_ulim_add]: limits along F are additive,
    2.1.1, p. 51. *)
Lemma indecomposable_ulim_add (F : set_system nat) (u v : nat -> R)
    (p q : R) :
  Filter F -> ulim F u p -> ulim F v q ->
  ulim F (fun i => u i + v i) (p + q).
Proof.
move=> hF hu hv e he.
have he2 : 0 < e / 2 by apply: divr_gt0.
apply: filterS (filterI (hu _ he2) (hv _ he2))=> i /= [h1 h2].
have e1 : u i + v i - (p + q) = (u i - p) + (v i - q) by rewrite opprD
  addrACA.
rewrite e1; apply: le_lt_trans (ler_normD _ _) _.
have := splitr e; lra.
Qed.

(** Source for [indecomposable_ulim_sum]: the limit of a finite sum
    is the sum of the limits, 2.1.1, p. 51. *)
Lemma indecomposable_ulim_sum (F : set_system nat) (J : nat)
    (u : nat -> nat -> R) (p : nat -> R) :
  Filter F -> (forall k, (k < J)%N -> ulim F (u k) (p k)) ->
  ulim F (fun i => \sum_(k < J) u k i) (\sum_(k < J) p k).
Proof.
move=> hF; elim: J=> [|J ih] h.
  move=> e he; apply: filterS filterT=> i _ /=.
  by rewrite !big_ord0 subrr normr0.
have h1 : forall k, (k < J)%N -> ulim F (u k) (p k).
  by move=> k hk; apply: h; exact: ltnW.
have := indecomposable_ulim_add hF (ih h1) (h J (ltnSn J)).
move=> hs e he; apply: filterS (hs e he)=> i /=.
by rewrite !big_ord_recr.
Qed.

(** Source for [indecomposable_ulim_inverse]: 1/(i+1) tends to 0 along
    an ultrafilter containing every {i : i >= N}, 2.1.1, p. 51. *)
Lemma indecomposable_ulim_inverse (F : set_system nat) :
  Filter F -> (forall N, F [set i | (N <= i)%N]) ->
  ulim F (fun i => (i.+1%:R)^-1) 0.
Proof.
move=> hF hN e he.
have [N hN1] : exists N : nat, e^-1 < N.+1%:R.
  by eexists; exact: truncnS_gt.
have hNe : (N.+1%:R)^-1 < e.
  by rewrite -[e]invrK ltf_pV2 ?posrE ?invr_gt0 ?ltr0n.
apply: filterS (hN N)=> i /= hi.
rewrite subr0 ger0_norm ?invr_ge0 //.
apply: le_lt_trans hNe; rewrite lef_pV2 ?posrE ?ltr0n // ler_nat.
by rewrite ltnS.
Qed.

(** Source for [indecomposable_le_epsilon]: x <= y if x <= y + e for
    every e > 0, 2.1.1, p. 51 (order completeness of R is not
    needed). *)
Lemma indecomposable_le_epsilon (x y : R) :
  (forall e, 0 < e -> x <= y + e) -> x <= y.
Proof.
move=> h; case: (lerP x y)=> // hyx.
have := h ((x - y) / 2); rewrite divr_gt0 // ?subr_gt0 // => /(_ isT).
lra.
Qed.

(** Source for [indecomposable_ulim_sub]: limits along F are
    compatible with subtraction, 2.1.1, p. 51. *)
Lemma indecomposable_ulim_sub (F : set_system nat) (u v : nat -> R)
    (p q : R) :
  Filter F -> ulim F u p -> ulim F v q ->
  ulim F (fun i => u i - v i) (p - q).
Proof.
move=> hF hu hv e he.
have he2 : 0 < e / 2 by apply: divr_gt0.
apply: filterS (filterI (hu _ he2) (hv _ he2))=> i [h1 h2].
move: h1 h2=> /= h1 h2; rewrite /=.
move: h1 h2; rewrite !ltr_norml.
case/andP=> h1 h2; case/andP=> h3 h4.
by have := splitr e; move=> hs; apply/andP; split; lra.
Qed.

(** Source for [indecomposable_ulim_abs_le]: |p| <= c for the limit
    p along a proper filter of a sequence with |u_i| <= c, 2.1.1,
    p. 51. *)
Lemma indecomposable_ulim_abs_le (F : set_system nat) (u : nat -> R)
    (p c : R) :
  ProperFilter F -> ulim F u p -> (forall i, `|u i| <= c) -> `|p| <= c.
Proof.
move=> hP hu hc; apply: indecomposable_le_epsilon=> e he.
have [i hi] := filter_ex (hu e he).
move: hi=> /= hi.
have h1 := hc i.
have h2 := ler_normD (u i) (p - u i).
rewrite addrC subrK distrC in h2.
lra.
Qed.

(** Source for [indecomposable_ulim_squeeze]: u_i tends to p along F
    if |u_i - p| <= r_i b with b >= 0 and r_i tending to 0, 2.1.1,
    p. 51. *)
Lemma indecomposable_ulim_squeeze (F : set_system nat) (u r : nat -> R)
    (p b : R) :
  Filter F -> 0 <= b -> ulim F r 0 -> (forall i, `|u i - p| <= r i * b) ->
  ulim F u p.
Proof.
move=> hF hb hr hu e he.
have hb1 : 0 < b + 1 by lra.
have he1 : 0 < e / (b + 1) by apply: divr_gt0.
apply: filterS (hr _ he1)=> i /= hi.
rewrite subr0 in hi.
have h1 : r i * b <= `|r i| * b by apply: ler_wpM2r=> //; exact: ler_norm.
have h2 : `|r i| * b <= e / (b + 1) * b by apply: ler_wpM2r=> //; exact: ltW.
have h3 : e / (b + 1) * b < e.
  by rewrite mulrAC ltr_pdivrMr // mulrDr mulr1 ltrDl.
have h4 := hu i.
lra.
Qed.

Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation RT := (real_line_metric R).

(** Source for [indecomposable_ulim_point]: a sequence in a compact
    set A of R^n has a limit in A along an ultrafilter, 2.10.21,
    p. 182 (compactness through ultrafilters), as used in 4.2.25,
    p. 421. *)
Lemma indecomposable_ulim_point (F : set_system nat) (A : set XT)
    (v : nat -> X) :
  UltraFilter F -> compact A -> (forall i, A (v i)) ->
  exists y : X, A y /\
    forall e : R, 0 < e -> F [set i | NX (v i - y) < e].
Proof.
move=> hU hA hv.
have hP : ProperFilter F := @ultra_proper nat F hU.
have hG : ProperFilter ((v : nat -> XT) @ F) :=
  fmap_proper_filter (v : nat -> XT) hP.
have hB : ((v : nat -> XT) @ F) A.
  change (F [set i | A (v i)]).
  by apply: filterS filterT=> i _; exact: hv.
have [y [hyA hy]] := hA _ hG hB.
exists y; split=> // e he.
case: (in_ultra_setVsetC [set i | NX (v i - y) < e] hU)=> // hNot.
exfalso.
have hN : nbhs y (ball y e) := nbhsx_ballx y e he.
have [x [hx1 hx2]] := hy [set x : XT | ~ NX (x - y) < e] (ball y e) hNot hN.
apply: hx1; move: hx2; rewrite ballEmdist /= real_norm_metric_distanceE.
by rewrite (real_seminorm_subtract hNX.1).
Qed.

(** Source for [indecomposable_ulim_lipschitz]: a pointwise limit
    along F of maps g_i : R -> R^n with Lip(g_i) <= 1 has Lipschitz
    constant 1, 2.10.21, p. 182. *)
Lemma indecomposable_ulim_lipschitz (F : set_system nat)
    (u : nat -> R -> X) (f : R -> X) :
  ProperFilter F -> (forall i s t, NX (u i s - u i t) <= `|s - t|) ->
  (forall t e, 0 < e -> F [set i | NX (u i t - f t) < e]) ->
  forall s t, NX (f s - f t) <= `|s - t|.
Proof.
move=> hP hu hf s t.
apply: indecomposable_le_epsilon=> e he.
have he2 : 0 < e / 2 by apply: divr_gt0.
have [i [h1 h2]] := filter_ex (filterI (hf s _ he2) (hf t _ he2)).
move: h1 h2=> /= h1 h2.
have e1 : f s - f t = (f s - u i s) + (u i s - u i t) + (u i t - f t).
  by rewrite !addrA subrK addrNK.
rewrite e1.
apply: le_trans (real_seminorm_triangle hNX.1 _ _) _.
have h3 := real_seminorm_triangle hNX.1 (f s - u i s) (u i s - u i t).
have h4 := hu i s t.
rewrite (real_seminorm_subtract hNX.1) in h1.
have := splitr e; lra.
Qed.

(** Source for [indecomposable_ulim_uniform]: pointwise convergence
    along F of maps with Lipschitz constant 1 is uniform on [a, b],
    Federer 2.10.21, p. 182 ([lipschitz_pointwise_compact_uniform]). *)
Lemma indecomposable_ulim_uniform (F : set_system nat)
    (u : nat -> R -> X) (f : R -> X) (a b : R) :
  Filter F -> (forall i s t, NX (u i s - u i t) <= `|s - t|) ->
  (forall s t, NX (f s - f t) <= `|s - t|) ->
  (forall t e, 0 < e -> F [set i | NX (u i t - f t) < e]) ->
  forall e, 0 < e ->
    F [set i | forall t, a <= t <= b -> NX (u i t - f t) < e].
Proof.
move=> hF hu hf hpt e he.
pose U i : RT -> XT := u i.
pose G : RT -> XT := f.
have hG : @is_metric_lipschitz_bound R RT XT setT G 1.
  split; first exact: ler01.
  move=> x y _ _; rewrite real_norm_metric_distanceE
    real_line_metric_distanceE mul1r.
  exact: hf.
have hU i : @is_metric_lipschitz_bound R RT XT setT (U i) 1.
  split; first exact: ler01.
  move=> x y _ _; rewrite real_norm_metric_distanceE
    real_line_metric_distanceE mul1r.
  exact: hu.
have hPw : metric_functions_pointwise_converge F U G.
  move=> x e' he'; apply: filterS (hpt x e' he')=> i /=.
  by rewrite real_norm_metric_distanceE (real_seminorm_subtract hNX.1).
have hUn := (proj1 (@lipschitz_pointwise_compact_uniform R nat RT XT F hF
  U G 1 hG hU)) hPw.
have hK : @compact RT `[a, b] by exact: segment_compact.
apply: filterS (hUn _ hK e he)=> i /= h t ht.
have := h t; rewrite /= in_itv /= ht real_norm_metric_distanceE=> /(_ isT).
by rewrite (real_seminorm_subtract hNX.1).
Qed.

(** Source for [indecomposable_ulim_point_eq]: f(s) = f(t) for
    pointwise limits f of maps u_i : R -> R^n along a proper filter
    when |u_i(s) - u_i(t)| tends to 0, 2.1.1, p. 51, used for the
    limit curves of 4.2.25, p. 421. *)
Lemma indecomposable_ulim_point_eq (F : set_system nat)
    (u : nat -> R -> X) (f : R -> X) (s t : R) :
  ProperFilter F ->
  (forall e, 0 < e -> F [set i | NX (u i s - f s) < e]) ->
  (forall e, 0 < e -> F [set i | NX (u i t - f t) < e]) ->
  (forall e, 0 < e -> F [set i | NX (u i s - u i t) < e]) ->
  f s = f t.
Proof.
move=> hP hs ht hst.
have h0 : NX (f s - f t) <= 0.
  apply: indecomposable_le_epsilon=> e he; rewrite add0r.
  have he2 : 0 < e / 2 by apply: divr_gt0.
  have he4 : 0 < e / 2 / 2 by apply: divr_gt0.
  have [i [[h1 h2] h3]] := filter_ex (filterI (filterI (hs _ he4)
    (ht _ he4)) (hst _ he2)).
  move: h1 h2 h3=> /= h1 h2 h3.
  have e1 : f s - f t = (f s - u i s) + (u i s - u i t) + (u i t - f t).
    by rewrite !addrA subrK addrNK.
  rewrite e1.
  apply: le_trans (real_seminorm_triangle hNX.1 _ _) _.
  have h4 := real_seminorm_triangle hNX.1 (f s - u i s) (u i s - u i t).
  rewrite (real_seminorm_subtract hNX.1) in h1.
  have := splitr e; have := splitr (e / 2); lra.
have h00 : NX (f s - f t) = 0.
  by apply/eqP; rewrite eq_le h0 inner_norm_nonnegative.
apply/eqP; rewrite -subr_eq0.
by rewrite -(inner_norm_eq0 (@euclidean_inner_productP R n)) h00.
Qed.

Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation DT p := (@current_test_space R h2 n Full hFull p).
Local Notation action p := (@current_value R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).

(** Source for [indecomposable_ulim_mass]: if S_i(phi) converges to
    S(phi) along F for every test form phi and M(S_i) <= a_i with
    limit alpha, then M(S) <= alpha, the lower semicontinuity of M,
    Federer 4.1.7, p. 358 (M(S) = sup{S(phi) : ||phi|| <= 1}). *)
Lemma indecomposable_ulim_mass p (F : set_system nat) (S : nat -> C p)
    (T : C p) (a : nat -> R) (alpha : R) :
  ProperFilter F ->
  (forall phi : DT p, ulim F (fun i => action p (S i) phi)
    (action p T phi)) ->
  (forall i, (M p (S i) <= (a i)%:E)%E) -> ulim F a alpha ->
  (M p T <= alpha%:E)%E.
Proof.
move=> hP hS hM ha.
apply: (extended_supremum_least (@CurrentMass.laws R h2 n p Full hFull T))
  => z [phi [hphi <-]].
rewrite lee_fin.
apply: (indecomposable_ulim_le hP (hS phi) ha).
apply: filterS filterT=> i _ /=.
have h := @current_mass_unit_test_upper R h2 n p Full hFull (S i) phi hphi.
by rewrite -lee_fin; exact: le_trans h (hM i).
Qed.

(** Source for [indecomposable_ulim_boundary]: dS_i(phi) = S_i(d phi)
    converges to dS(phi) when S_i converges weakly to S along F,
    Federer 4.1.7, p. 356. *)
Lemma indecomposable_ulim_boundary p (F : set_system nat)
    (S : nat -> C p.+1) (T : C p.+1) :
  Filter F ->
  (forall phi : DT p.+1, ulim F (fun i => action p.+1 (S i) phi)
    (action p.+1 T phi)) ->
  forall phi : DT p, ulim F (fun i => action p (bd p (S i)) phi)
    (action p (bd p T) phi).
Proof.
move=> hF hS phi e he.
have := hS (@current_test_exterior_derivative R h2 n p Full hFull phi) e he.
apply: filterS=> i /=.
by rewrite !current_boundary_evaluation.
Qed.
End IndecomposableCurveUltrafilter.
