(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 2.8 (lem:K), third paragraph: the set of maps satisfying 2.8(2)
    with some admissible map is convex and closed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates Hom InnerNorm InnerProductUP InnerProductLaws
  InnerNormInequalities HomInner OperatorNorm HomOperatorNorm
  EuclideanLinearMaps LinearBasis OrthonormalFamilies OrthonormalParseval
  EuclideanStiefelInnerSplitting TraceDefinition RealNormUP NormMetric
  FiniteNormEquivalence HomSpaceNormTopology InnerConvex ConvexHull TensorUP
  HilbertFormCompactness Bilinear.
From DPGPR Require Import DgprHomNorms DgprOrthonormalCoordinates.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts HsysHadamard.
From Kolasinski2026 Require Import HsysAdmissible.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DistortionClosed.
Variables (R : realType) (n : nat).
Local Notation Z := (R_n R n.+1).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation NZ := (inner_norm hZ).
Local Notation dotZ := (@euclidean_inner_product R n.+1).
Local Notation hH := (hom_inner_productP hZ hZ heZ).
Local Notation NH := (hom_norm hZ hZ heZ).
Local Notation hNH := (inner_norm_real_norm hH).
Local Notation M := (real_norm_metric_space hNH).

(** Source for [hsys_hom_subE]: Kolasiński (2026), proof of 2.8,
    evaluation of a difference of linear maps. Supporting lemma. *)
Lemma hsys_hom_subE (Y Y' : Hom Z Z) x : (Y - Y') x = Y x - Y' x.
Proof.
by rewrite hom_addE; congr (_ + _).
Qed.

(** Source for [hsys_inner_map_diff]: Kolasiński (2026), proof of 2.8,
    X(x) • y - X'(x) • y <= |X - X'| |x| |y|. Supporting lemma. *)
Lemma hsys_inner_map_diff (Y Y' : Hom Z Z) x y :
  dotZ (Y x) y - dotZ (Y' x) y <= NH (Y - Y') * NZ x * NZ y.
Proof.
rewrite -(bilBl (inner_bilinear hZ)) -hsys_hom_subE.
exact: le_trans (ler_norm _) (hsys_inner_map_bound _ _ _).
Qed.

(** Source for [hsys_trace_bound]: Kolasiński (2026), proof of 2.8, |trace
    Y| <= (n + 1) |Y|, so that the trace passes to limits. Supporting
    lemma. *)
Lemma hsys_trace_bound (Y : Hom Z Z) : `|hsys_trace Y| <= n.+1%:R * NH Y.
Proof.
have ho := @euclidean_coordinate_orthonormal_family R n.+1.
rewrite (hsys_traceE Y heZ ho).
apply: le_trans (ler_norm_sum _ _ _) _.
have h1 i : NZ (@coordinate_basis R n.+1 i) = 1.
  by apply: inner_norm_value => //; rewrite ho eqxx expr1n.
have hle : \sum_i `|dotZ (Y (@coordinate_basis R n.+1 i))
    (@coordinate_basis R n.+1 i)| <= \sum_(i < n.+1) NH Y.
  apply: ler_sum => i _.
  have := hsys_inner_map_bound Y (@coordinate_basis R n.+1 i)
    (@coordinate_basis R n.+1 i).
  by rewrite h1 !mulr1.
by apply: le_trans hle _; rewrite sumr_const card_ord mulr_natl.
Qed.

(** Source for [hsys_limit_le]: Kolasiński (2026), proof of 2.8, third
    paragraph: an inequality g(X_k, N_k) <= u that holds along
    approximations of (X, N), with g Lipschitz, holds at (X, N).
    Supporting lemma for the passage to limits. *)
Lemma hsys_limit_le (g : Hom Z Z -> Hom Z Z -> R) (c u : R)
    (Xs Ns : nat -> Hom Z Z) (X N : Hom Z Z) : 0 <= c ->
  (forall Y Y' K K',
    `|g Y K - g Y' K'| <= c * NH (Y - Y') + c * NH (K - K')) ->
  (forall e, 0 < e -> exists k, NH (X - Xs k) < e /\ NH (N - Ns k) < e) ->
  (forall k, g (Xs k) (Ns k) <= u) -> g X N <= u.
Proof.
move=> hc hg happ hu.
have key e : 0 < e -> g X N <= u + (c + c) * e.
  move=> he; have [k [hX hN]] := happ e he.
  have h := le_trans (ler_norm _) (hg X (Xs k) N (Ns k)).
  apply: le_trans (_ : g X N <= g (Xs k) (Ns k) +
    (c * NH (X - Xs k) + c * NH (N - Ns k))) _.
    by rewrite -lerBlDl.
  apply: lerD (hu k) _; rewrite mulrDl.
  by apply: lerD; apply: ler_wpM2l => //; exact: ltW.
have [c0|hc0] := eqVneq c 0.
  by have := key 1 ltr01; rewrite c0 addr0 mul0r addr0.
apply/ler_addgt0Pr => e he.
have hcc : 0 < c + c by rewrite addr_gt0 // lt0r hc0 hc.
have := key (e / (c + c)) (divr_gt0 he hcc).
by rewrite [X in _ <= _ + X]mulrC divfK ?gt_eqF.
Qed.

(** Source for [hsys_limit_ge]: Kolasiński (2026), proof of 2.8, third
    paragraph: the reverse inequality of [hsys_limit_le]. Supporting
    lemma. *)
Lemma hsys_limit_ge (g : Hom Z Z -> Hom Z Z -> R) (c u : R)
    (Xs Ns : nat -> Hom Z Z) (X N : Hom Z Z) : 0 <= c ->
  (forall Y Y' K K',
    `|g Y K - g Y' K'| <= c * NH (Y - Y') + c * NH (K - K')) ->
  (forall e, 0 < e -> exists k, NH (X - Xs k) < e /\ NH (N - Ns k) < e) ->
  (forall k, u <= g (Xs k) (Ns k)) -> u <= g X N.
Proof.
move=> hc hg happ hu; rewrite -lerN2.
apply: (@hsys_limit_le (fun Y K => - g Y K) c (- u) Xs Ns) => //.
  by move=> Y Y' K K'; rewrite -opprD normrN.
by move=> k; rewrite lerN2.
Qed.

(** Source for [hsys_limit_eq]: Kolasiński (2026), proof of 2.8, third
    paragraph: identities pass to limits. Supporting lemma. *)
Lemma hsys_limit_eq (g : Hom Z Z -> Hom Z Z -> R) (c u : R)
    (Xs Ns : nat -> Hom Z Z) (X N : Hom Z Z) : 0 <= c ->
  (forall Y Y' K K',
    `|g Y K - g Y' K'| <= c * NH (Y - Y') + c * NH (K - K')) ->
  (forall e, 0 < e -> exists k, NH (X - Xs k) < e /\ NH (N - Ns k) < e) ->
  (forall k, g (Xs k) (Ns k) = u) -> g X N = u.
Proof.
move=> hc hg happ hu; apply/eqP; rewrite eq_le.
rewrite (hsys_limit_le hc hg happ) ?(hsys_limit_ge hc hg happ) // => k.
  by rewrite hu.
by rewrite hu.
Qed.

(** Source for [hsys_inner_map_lip]: Kolasiński (2026), proof of 2.8,
    |X(x) • y - X'(x) • y| <= |X - X'| |x| |y|. Supporting lemma. *)
Lemma hsys_inner_map_lip (Y Y' : Hom Z Z) x y :
  `|dotZ (Y x) y - dotZ (Y' x) y| <= NH (Y - Y') * (NZ x * NZ y).
Proof.
rewrite -(bilBl (inner_bilinear hZ)) -hsys_hom_subE mulrA.
exact: hsys_inner_map_bound.
Qed.

(** Source for [hsys_traceB]: Kolasiński (2026), proof of 2.8, the trace
    of a difference; Federer 1.4.5. *)
Lemma hsys_traceB (Y Y' : Hom Z Z) :
  hsys_trace (Y - Y') = hsys_trace Y - hsys_trace Y'.
Proof. by rewrite /hsys_trace linearB. Qed.

(** Source for [hsys_hom_norm_ge0]: Kolasiński (2026), 2.1, |Y| >= 0.
    Supporting lemma. *)
Lemma hsys_hom_norm_ge0 (Y : Hom Z Z) : 0 <= NH Y.
Proof. exact: inner_norm_nonnegative. Qed.

(** Source for [hsys_admissible_limit]: Kolasiński (2026), proof of 2.8,
    first paragraph: limits of admissible maps are admissible. *)
Lemma hsys_admissible_limit (Xs Ns : nat -> Hom Z Z) (X N : Hom Z Z) :
  (forall e, 0 < e -> exists k, NH (X - Xs k) < e /\ NH (N - Ns k) < e) ->
  (forall k, hsys_admissible (Xs k)) -> hsys_admissible X.
Proof.
move=> happ hXs; split.
- move=> x y; apply/eqP; rewrite (inner_symmetric hZ x) -subr_eq0; apply/eqP.
  pose c := NZ x * NZ y + NZ y * NZ x.
  have hc : 0 <= c by rewrite addr_ge0 // mulr_ge0 // inner_norm_nonnegative.
  apply: (@hsys_limit_eq (fun Y _ => dotZ (Y x) y - dotZ (Y y) x) c 0 Xs Ns
    X N hc _ happ).
    move=> Y Y' K K'.
    have -> : dotZ (Y x) y - dotZ (Y y) x - (dotZ (Y' x) y - dotZ (Y' y) x) =
      (dotZ (Y x) y - dotZ (Y' x) y) - (dotZ (Y y) x - dotZ (Y' y) x).
      by ring.
    apply: le_trans (ler_normB _ _) _.
    apply: le_trans (lerD (hsys_inner_map_lip _ _ _ _)
      (hsys_inner_map_lip _ _ _ _)) _.
    rewrite -mulrDr mulrC lerDl; apply: mulr_ge0 => //.
    exact: hsys_hom_norm_ge0.
  move=> k; have [hs _ _] := hXs k.
  by rewrite hs (inner_symmetric hZ x) subrr.
- move=> w; pose c := NZ w * NZ w.
  have hc : 0 <= c by rewrite mulr_ge0 // inner_norm_nonnegative.
  apply: (@hsys_limit_ge (fun Y _ => dotZ (Y w) w) c 0 Xs Ns X N hc _ happ).
    move=> Y Y' K K'; apply: le_trans (hsys_inner_map_lip _ _ _ _) _.
    rewrite mulrC lerDl; apply: mulr_ge0 => //; exact: hsys_hom_norm_ge0.
  by move=> k; have [_ hn _] := hXs k; exact: hn.
pose c : R := n.+1%:R.
have hc : 0 <= c by rewrite ler0n.
apply: (@hsys_limit_eq (fun Y _ => hsys_trace Y) c 1 Xs Ns X N hc _ happ).
  move=> Y Y' K K'; rewrite -hsys_traceB.
  apply: le_trans (hsys_trace_bound _) _.
  rewrite lerDl; apply: mulr_ge0 => //; exact: hsys_hom_norm_ge0.
by move=> k; have [_ _ ht] := hXs k.
Qed.

(** Source for [hsys_condition_KS_limit]: Kolasiński (2026), proof of 2.8,
    third paragraph: 2.8(2) passes to limits of the pairs (X, N). *)
Lemma hsys_condition_KS_limit (kappa : R) (Xs Ns : nat -> Hom Z Z)
    (X N : Hom Z Z) :
  (forall e, 0 < e -> exists k, NH (X - Xs k) < e /\ NH (N - Ns k) < e) ->
  (forall k, hsys_condition_KS kappa (Xs k) (Ns k)) ->
  hsys_condition_KS kappa X N.
Proof.
move=> happ hKS w; rewrite -subr_ge0.
pose g Y K := dotZ (Y w) w - kappa ^- 2 * (dotZ w w - dotZ (K w) w).
pose c := NZ w * NZ w + kappa ^- 2 * (NZ w * NZ w).
have hww : 0 <= NZ w * NZ w by rewrite mulr_ge0 // inner_norm_nonnegative.
have hk2 : 0 <= kappa ^- 2 by rewrite invr_ge0 sqr_ge0.
have hc : 0 <= c by rewrite addr_ge0 // mulr_ge0.
apply: (@hsys_limit_ge g c 0 Xs Ns X N hc _ happ).
  move=> Y Y' K K'.
  have -> : g Y K - g Y' K' = (dotZ (Y w) w - dotZ (Y' w) w) +
      kappa ^- 2 * (dotZ (K w) w - dotZ (K' w) w).
    by rewrite /g; ring.
  apply: le_trans (ler_normD _ _) _; rewrite normrM ger0_norm //.
  apply: lerD.
    apply: le_trans (hsys_inner_map_lip _ _ _ _) _.
    rewrite [X in _ <= X]mulrC; apply: ler_wpM2l.
      exact: hsys_hom_norm_ge0.
    by rewrite lerDl; exact: mulr_ge0.
  apply: le_trans (ler_wpM2l hk2 (hsys_inner_map_lip _ _ _ _)) _.
  rewrite mulrCA [X in _ <= X]mulrC; apply: ler_wpM2l.
    exact: hsys_hom_norm_ge0.
  by rewrite lerDr.
by move=> k; rewrite /g subr_ge0; exact: hKS.
Qed.

(** Source for [hsys_distortion_admissible_closed]: Kolasiński (2026),
    proof of 2.8, third paragraph: limits of maps X satisfying 2.8(2) with
    admissible maps N satisfy 2.8(2) with some admissible N. The
    admissible maps N_k lie in the compact unit ball of Hom(R^(n+1),
    R^(n+1)) ([finite_norm_closed_ball_compact], Federer 1.7.1 and
    2.7.16); a cluster point of the sequence replaces the convergent
    subsequence of the manuscript. *)
Theorem hsys_distortion_admissible_closed (kappa : R) (X : M) :
  closure (hsys_distortion_admissible kappa : set M) X ->
  hsys_distortion_admissible kappa X.
Proof.
move=> /hsys_norm_closureP hcl.
have hseq (k : nat) : exists p : Hom Z Z * Hom Z Z,
    [/\ NH (X - p.1) < k.+1%:R^-1, hsys_admissible p.1, hsys_admissible p.2
      & hsys_condition_KS kappa p.1 p.2].
  have hk : 0 < k.+1%:R^-1 :> R by rewrite invr_gt0 ltr0Sn.
  have [Y [[hYs hYn hYt [K [hK hKS]]] hXY]] := hcl _ hk.
  by exists (Y, K); split.
have [f hf] := choice hseq.
pose Xs k := (f k).1; pose Ns k := (f k).2.
have hXs k : NH (X - Xs k) < k.+1%:R^-1 by have [] := hf k.
have hXa k : hsys_admissible (Xs k) by have [] := hf k.
have hNa k : hsys_admissible (Ns k) by have [] := hf k.
have hKS k : hsys_condition_KS kappa (Xs k) (Ns k) by have [] := hf k.
have [m [u hu]] := hom_space_finite_basis heZ heZ.
have hball k : NH (Ns k - 0) <= 1.
  have [hs hn ht] := hNa k; rewrite subr0 -ht.
  exact: hsys_hom_norm_le_trace.
have hF : (Ns @ \oo) [set y : M | NH (y - 0) <= 1].
  by exists 0%N => // k _; exact: hball.
have [N [hNb hNc]] := @finite_norm_closed_ball_compact R _ _ u hu _ hNH 0 1
  (Ns @ \oo) _ hF.
have happ e : 0 < e -> exists k, NH (X - Xs k) < e /\ NH (N - Ns k) < e.
  move=> he; have he1 : 0 <= e^-1 by rewrite invr_ge0 ltW.
  have hK := archi_boundP he1.
  set K := Num.Def.archi_bound e^-1 in hK.
  have hA : (Ns @ \oo) [set y | exists2 k, (K <= k)%N & y = Ns k].
    by exists K => // k /= hk; exists k.
  have [y [[k hk ->] hy]] := hNc _ _ hA (nbhsx_ballx N e he).
  exists k; split.
    apply: lt_trans (hXs k) _.
    rewrite -[e]invrK ltf_pV2 ?posrE ?invr_gt0 ?ltr0Sn //.
    by apply: lt_le_trans hK _; rewrite ler_nat; exact: leqW.
  by move: hy; rewrite ballEmdist /= real_norm_metric_distanceE.
have happ' e : 0 < e -> exists k, NH (N - Ns k) < e /\ NH (X - Xs k) < e.
  by move=> he; have [k [h1 h2]] := happ e he; exists k.
have [hs hn ht] := hsys_admissible_limit happ hXa.
split=> //; exists N; split.
  exact: hsys_admissible_limit happ' hNa.
exact: hsys_condition_KS_limit happ hKS.
Qed.

(** Source for [hsys_distortion_admissible_convex]: Kolasiński (2026),
    proof of 2.8, third paragraph: convex combinations of maps X_i
    satisfying 2.8(2) with admissible N_i satisfy 2.8(2) with the convex
    combination of the N_i. *)
Lemma hsys_distortion_admissible_convex (kappa : R) :
  is_inner_convex (@hsys_distortion_admissible R n kappa).
Proof.
move=> X1 X2 [hs1 hn1 ht1 [N1 [[hNs1 hNn1 hNt1] hK1]]].
move=> [hs2 hn2 ht2 [N2 [[hNs2 hNn2 hNt2] hK2]]] t ht0 ht1'.
have hl (P Q : Hom Z Z) x y : dotZ (((1 - t) *: P + t *: Q) x) y =
    (1 - t) * dotZ (P x) y + t * dotZ (Q x) y.
  by rewrite hom_addE !hom_scaleE (bilDl (inner_bilinear hZ))
    !(dgpr_innerZl hZ).
have hr (P Q : Hom Z Z) x y : dotZ x (((1 - t) *: P + t *: Q) y) =
    (1 - t) * dotZ x (P y) + t * dotZ x (Q y).
  by rewrite hom_addE !hom_scaleE (bilDr (inner_bilinear hZ))
    !(dgpr_innerZr hZ).
have ht : forall P Q : Hom Z Z, hsys_trace P = 1 -> hsys_trace Q = 1 ->
    hsys_trace ((1 - t) *: P + t *: Q) = 1.
  by move=> P Q hP hQ; rewrite hsys_traceD !hsys_traceZ hP hQ !mulr1 subrK.
have ht2' : 0 <= 1 - t by rewrite subr_ge0.
split.
- by move=> x y; rewrite hl hr hs1 hs2.
- by move=> w; rewrite hl addr_ge0 // mulr_ge0.
- exact: ht.
exists ((1 - t) *: N1 + t *: N2); split.
  split.
  - by move=> x y; rewrite hl hr hNs1 hNs2.
  - by move=> w; rewrite hl addr_ge0 // mulr_ge0.
  - exact: ht.
move=> w; rewrite !hl.
have -> : kappa ^- 2 * (dotZ w w - ((1 - t) * dotZ (N1 w) w +
    t * dotZ (N2 w) w)) =
    (1 - t) * (kappa ^- 2 * (dotZ w w - dotZ (N1 w) w)) +
    t * (kappa ^- 2 * (dotZ w w - dotZ (N2 w) w)) by ring.
exact: lerD (ler_wpM2l ht2' (hK1 w)) (ler_wpM2l ht0 (hK2 w)).
Qed.

End DistortionClosed.
