(** Federer (1969), 4.2.25, p. 421: the currents f#[a, b] for
    Lipschitzian maps f : R -> R^n.  Supporting file.

    The second assertion of p. 421 concerns f#[0, M(T)] for a map
    f : R -> R^n with Lip(f) <= 1, where [0, M(T)] is the oriented
    interval of 4.1.8, p. 362, and f# is the Lipschitz image of 4.1.14,
    p. 371.  Here R is identified with R^1 by [euclidean_one_embed]
    (2.6.5, p. 119), the interval [a, b] is the oriented segment
    [indecomposable_segment] in R^1, and
      [indecomposable_curve] g a b = g#[a, b]
    for every locally Lipschitzian g : R^1 -> R^n (zero otherwise).
    The file proves, for such g:
      d g#[a, b] = delta_g(b) - delta_g(a)          (4.1.14, 4.1.8),
      M(g#[a, b]) <= L |b - a| if Lip(g) <= L     (4.1.14, p. 371),
      g#[a, b] + g#[b, c] = g#[a, c]               (4.1.11, p. 365),
      g#[a, b] depends only on g on [a, b]          (4.1.15, p. 373),
      (g o A)#[a, b] = g#[A(a), A(b)] for affine A  (4.1.14, 4.1.11),
      h#(g#[a, b]) = (h o g)#[a, b]                (4.1.14, p. 371),
      g#[a, b] is an integral current               (4.1.24, p. 380),
    and the support of g#[a, b] lies in the image of [a, b]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom AffineMaps RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  EuclideanOneNormDifferential LipschitzUP LipschitzBasic
  MetricLocalLipschitzComposition SmoothCompactSet CurrentSpaces
  CurrentBoundary CurrentDirac DiracCurrentBounds CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic NormalCurrentsUP FlatCurrentsUP
  FlatCurrentUnion CurrentNormalOriginalFlat CurrentLocallyFlatBoundary
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatDiracPushforward
  CurrentFlatLipschitzMassDifference CurrentFlatPushforwardZero
  CurrentFlatLipschitzSupportAgreement CurrentFlatLipschitzComposition
  FlatBoxRigidityBox RectifiableCurrentApproximationUP
  RectifiableCurrentPushforward IntegralCurrentClassesUP InnerConvex
  CurrentMassZeroDetection CurrentLipschitzCompactImage
  IndecomposableCurveSegment.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurveCurrent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation Fu d := (fun _ : E d => True).
Local Notation hFu d :=
  (fun (x : E d) (_ : True) => @norm_full_domain_interior R (E d) (N d) x).
Local Notation C d p := (@current_space R h2 d (Fu d) (hFu d) p).
Local Notation bd d j T := (@current_boundary R h2 d j (Fu d) (hFu d) T).
Local Notation delta d x := (@dirac_current R h2 d (Fu d) (hFu d) x).
Local Notation M d p T := (@CurrentMass.value R h2 d p (Fu d) (hFu d) T).
Local Notation spt d p T := (@current_support R h2 d (Fu d) (hFu d) p T).
Local Notation MT d := (real_norm_metric_space (hN d)).
Local Notation LocLip d nu g :=
  (@is_locally_metric_lipschitz R (MT d) (MT nu) (Fu d) g).
Local Notation Push d nu p g hL T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 d nu p (Fu d) (Fu nu)
    (hFu d) (hFu nu) g (fun _ _ => Logic.I) hL T hT).
Local Notation seg d a b := (@indecomposable_segment R h2 d a b).
Local Notation emb := (@euclidean_one_embed R).
Local Notation prj := (@euclidean_one_project R).
Local Notation hSegFlat a b :=
  (@indecomposable_segment_flat R h2 1%N (emb a) (emb b)).

(** Source for [indecomposable_lipschitz]: Lip(g) <= L, Federer 2.2.7,
    p. 63, for g : R^1 -> R^n, as in "Lip(f) <= 1" in 4.2.25, p. 421.
    Definition. *)
Definition indecomposable_lipschitz (g : E 1%N -> E n) (L : R) : Prop :=
  0 <= L /\ forall x y, N n (g x - g y) <= L * N 1%N (x - y).

(** Source for [indecomposable_curve]: the current g#[a, b] of
    Federer 4.2.25, p. 421, for locally Lipschitzian g (4.1.14, p. 371),
    and zero otherwise.  Definition. *)
Definition indecomposable_curve (g : E 1%N -> E n) (a b : R) : C n 1%N :=
  match pselect (LocLip 1%N n g) with
  | left hL => Push 1%N n 1%N g hL (seg 1%N (emb a) (emb b)) (hSegFlat a b)
  | right _ => 0
  end.

Local Notation curve := indecomposable_curve.

(** Source for [indecomposable_embed_norm]: |emb(a) - emb(b)| =
    |a - b| for the identification of R with R^1, Federer 2.6.5,
    p. 119. *)
Lemma indecomposable_embed_norm (a b : R) : N 1%N (emb a - emb b) = `|a - b|.
Proof.
rewrite euclidean_one_norm_coordinate /euclidean_one_embed !ffunE.
by [].
Qed.

(** Source for [indecomposable_lipschitz_bound]: Lip(g) <= L in the
    metric form of Federer 2.2.7, p. 63. *)
Lemma indecomposable_lipschitz_bound (g : E 1%N -> E n) (L : R) :
  indecomposable_lipschitz g L ->
  @is_metric_lipschitz_bound R (MT 1%N) (MT n) (Fu 1%N) g L.
Proof.
move=> [hL hg]; split=> // x y _ _.
rewrite !real_norm_metric_distanceE; exact: hg.
Qed.

(** Source for [indecomposable_lipschitz_local]: a Lipschitzian map is
    locally Lipschitzian, Federer 2.2.7, p. 64. *)
Lemma indecomposable_lipschitz_local (g : E 1%N -> E n) (L : R) :
  indecomposable_lipschitz g L -> LocLip 1%N n g.
Proof.
move=> hg; apply: metric_lipschitz_is_local; exists (L + 1).
have [hL _] := hg.
split; first lra.
have [_ hb] := indecomposable_lipschitz_bound hg.
split; first lra.
move=> x y hx hy; apply: le_trans (hb x y hx hy) _.
apply: ler_wpM2r; first exact: mdist_ge0.
lra.
Qed.

(** Source for [indecomposable_curve_value]: g#[a, b] is the flat
    Lipschitz image of 4.1.14, p. 371, for every proof of its
    hypotheses, Federer 4.2.25, p. 421. *)
Lemma indecomposable_curve_value (g : E 1%N -> E n) (a b : R)
    (hL : LocLip 1%N n g) hT :
  curve g a b = Push 1%N n 1%N g hL (seg 1%N (emb a) (emb b)) hT.
Proof.
rewrite /indecomposable_curve; case: pselect=> [hL'|hNot].
  by rewrite (Prop_irrelevance hL' hL) (Prop_irrelevance (hSegFlat a b) hT).
by exfalso; exact: hNot hL.
Qed.

(** Source for [indecomposable_curve_boundary]: d g#[a, b] =
    g#(delta_b - delta_a) = delta_g(b) - delta_g(a), Federer 4.1.14,
    p. 371, with 4.1.8, p. 362. *)
Lemma indecomposable_curve_boundary (g : E 1%N -> E n) (a b : R) :
  LocLip 1%N n g ->
  bd n 0%N (curve g a b) = delta n (g (emb b)) - delta n (g (emb a)).
Proof.
move=> hL.
rewrite (indecomposable_curve_value hL (hSegFlat a b)).
have hB := @flat_current_boundary R h2 1%N 0%N (Fu 1%N) (hFu 1%N)
  (seg 1%N (emb a) (emb b)) (hSegFlat a b).
rewrite (@current_flat_lipschitz_pushforward_boundary R h2 1%N n 0%N
  (Fu 1%N) (Fu n) (hFu 1%N) (hFu n) g (fun _ _ => Logic.I) hL
  (seg 1%N (emb a) (emb b)) (hSegFlat a b) hB).
move: hB; rewrite indecomposable_segment_boundary=> hB.
have hDb := current_normal_original_flat
  (@dirac_current_normal R h2 1%N (Fu 1%N) (hFu 1%N) (emb b) Logic.I).
have hDa := current_normal_original_flat
  (@dirac_current_normal R h2 1%N (Fu 1%N) (hFu 1%N) (emb a) Logic.I).
rewrite (@current_flat_lipschitz_pushforward_subtract R h2 1%N n 0%N
  (Fu 1%N) (Fu n) (hFu 1%N) (hFu n) g (fun _ _ => Logic.I) hL _ _
  hDb hDa hB).
by rewrite !current_flat_lipschitz_dirac_pushforward.
Qed.
(** Source for [indecomposable_curve_mass]: M(g#[a, b]) <= L |b - a|
    whenever Lip(g) <= L, Federer 4.1.14, p. 371, with
    M([a, b]) = |b - a|, 4.1.8, p. 362. *)
Lemma indecomposable_curve_mass (g : E 1%N -> E n) (L a b : R) :
  indecomposable_lipschitz g L ->
  (M n 1%N (curve g a b) <= (L * `|b - a|)%:E)%E.
Proof.
move=> hg.
have hL := indecomposable_lipschitz_local hg.
rewrite (indecomposable_curve_value hL (hSegFlat a b)).
have h0 := @flat_current_zero R h2 1%N 1%N (Fu 1%N) (hFu 1%N).
have hFin : (M 1%N 1%N (seg 1%N (emb a) (emb b) - 0) < +oo)%E.
  by rewrite subr0 indecomposable_segment_mass ltry.
have h := @current_flat_lipschitz_mass_difference_bound R h2 1%N n 1%N
  (Fu 1%N) (Fu n) (hFu 1%N) (hFu n) g (fun _ _ => Logic.I) hL
  (seg 1%N (emb a) (emb b)) 0 (hSegFlat a b) h0 L
  (indecomposable_lipschitz_bound hg) hFin.
rewrite (@current_flat_lipschitz_pushforward_zero R h2 1%N n 1%N (Fu 1%N)
  (Fu n) (hFu 1%N) (hFu n) g (fun _ _ => Logic.I) hL h0) !subr0 in h.
by rewrite indecomposable_segment_mass expr1 -EFinM
  indecomposable_embed_norm in h.
Qed.

(** Source for [indecomposable_curve_add]: g#[a, b] + g#[b, c] =
    g#[a, c], from [a, b] + [b, c] = [a, c] (4.1.11, p. 365) and the
    linearity of g#, Federer 4.1.14, p. 371. *)
Lemma indecomposable_curve_add (g : E 1%N -> E n) (a b c : R) :
  curve g a b + curve g b c = curve g a c.
Proof.
rewrite /indecomposable_curve; case: pselect=> [hL|_]; last by rewrite addr0.
have e := @indecomposable_line_segment_add R h2 (emb a) (emb b) (emb c).
have hLin := @current_flat_lipschitz_pushforward_linear R h2 1%N n 1%N
  (Fu 1%N) (Fu n) (hFu 1%N) (hFu n) g (fun _ _ => Logic.I) hL 1
  (seg 1%N (emb a) (emb b)) (seg 1%N (emb b) (emb c)) (hSegFlat a b)
  (hSegFlat b c).
rewrite -[X in X + _ = _]scale1r -hLin.
apply: current_flat_lipschitz_pushforward_congruence.
by rewrite scale1r e.
Qed.

(** Source for [indecomposable_interval_convex]: the interval
    {x : a <= x <= b} of R^1 is convex, Federer 1.7.13, p. 37 (with
    the identification of 2.6.5, p. 119). *)
Lemma indecomposable_interval_convex (a b : R) :
  is_inner_convex [set x : E 1%N | a <= prj x <= b].
Proof.
move=> x y hx hy t ht0 ht1.
have /andP [hx0 hx1] : a <= x ord0 <= b := hx.
have /andP [hy0 hy1] : a <= y ord0 <= b := hy.
have e (c u : R) : c *: (u : R^o) = c * u by [].
rewrite /= /euclidean_one_project !ffunE !e.
apply/andP; split; nra.
Qed.

(** Source for [indecomposable_curve_agree]: g#[a, b] depends only on
    g|[a, b], since spt [a, b] is contained in [a, b], Federer 4.1.15,
    p. 373, and 4.1.14, p. 371. *)
Lemma indecomposable_curve_agree (g h : E 1%N -> E n) (a b : R) :
  a <= b -> LocLip 1%N n g -> LocLip 1%N n h ->
  (forall t, a <= t <= b -> g (emb t) = h (emb t)) ->
  curve g a b = curve h a b.
Proof.
move=> hab hg hh he.
rewrite (indecomposable_curve_value hg (hSegFlat a b))
  (indecomposable_curve_value hh (hSegFlat a b)).
apply: current_flat_lipschitz_support_agreement=> x hx.
have ha : a <= prj (emb a) <= b by rewrite euclidean_one_embedK lexx hab.
have hb : a <= prj (emb b) <= b by rewrite euclidean_one_embedK lexx hab.
have hxH := @indecomposable_segment_convex_support R h2 1%N (emb a) (emb b)
  _ (@indecomposable_interval_convex a b) ha hb x hx.
by rewrite -[x]euclidean_one_projectK; apply: he.
Qed.

(** Source for [indecomposable_curve_support]: spt g#[a, b] is
    contained in g([a, b]), Federer 4.1.14, p. 371, and 4.1.11,
    p. 365. *)
Lemma indecomposable_curve_support (g : E 1%N -> E n) (a b : R) :
  a <= b -> LocLip 1%N n g ->
  spt n 1%N (curve g a b) `<=` [set g (emb t) | t in [set t | a <= t <= b]].
Proof.
move=> hab hg y.
rewrite (indecomposable_curve_value hg (hSegFlat a b))=> hy.
have [x hx <-] := @current_flat_lipschitz_pushforward_support R h2 1%N n
  1%N (Fu 1%N) (Fu n) (hFu 1%N) (hFu n) g (fun _ _ => Logic.I) hg
  (seg 1%N (emb a) (emb b)) (hSegFlat a b) y hy.
have ha : a <= prj (emb a) <= b by rewrite euclidean_one_embedK lexx hab.
have hb : a <= prj (emb b) <= b by rewrite euclidean_one_embedK lexx hab.
have hxH := @indecomposable_segment_convex_support R h2 1%N (emb a) (emb b)
  _ (@indecomposable_interval_convex a b) ha hb x hx.
by exists (prj x)=> //; rewrite euclidean_one_projectK.
Qed.

(** Source for [indecomposable_curve_integral]: g#[a, b] belongs to
    I_1(R^n), Federer 4.1.24, p. 380, since [a, b] belongs to
    I_1(R^1) and g# commutes with the boundary, 4.1.14, p. 371. *)
Lemma indecomposable_curve_integral (g : E 1%N -> E n) (a b : R) :
  LocLip 1%N n g ->
  @is_integral_current R h2 n (Fu n) (hFu n) 1%N (curve g a b).
Proof.
move=> hg.
have [K [hK1 hK0]] := @indecomposable_segment_integral R h2 1%N (emb a)
  (emb b).
rewrite (indecomposable_curve_value hg (hSegFlat a b)).
exists (@current_lipschitz_compact_image R 1%N n (Fu 1%N) (Fu n) (hFu 1%N)
  g (fun _ _ => Logic.I) hg K); split.
  exact: (@rectifiable_current_lipschitz_pushforward R h2 1%N n 1%N
    (Fu 1%N) (Fu n) (hFu 1%N) (hFu n) g (fun _ _ => Logic.I) hg K
    (seg 1%N (emb a) (emb b)) (hSegFlat a b) hK1).
have hB := @flat_current_boundary R h2 1%N 0%N (Fu 1%N) (hFu 1%N)
  (seg 1%N (emb a) (emb b)) (hSegFlat a b).
rewrite (@current_flat_lipschitz_pushforward_boundary R h2 1%N n 0%N
  (Fu 1%N) (Fu n) (hFu 1%N) (hFu n) g (fun _ _ => Logic.I) hg
  (seg 1%N (emb a) (emb b)) (hSegFlat a b) hB).
exact: (@rectifiable_current_lipschitz_pushforward R h2 1%N n 0%N
  (Fu 1%N) (Fu n) (hFu 1%N) (hFu n) g (fun _ _ => Logic.I) hg K
  _ hB hK0).
Qed.

(** Source for [indecomposable_curve_point]: g#[a, a] = 0, from
    g#[a, a] + g#[a, a] = g#[a, a], Federer 4.1.11, p. 365. *)
Lemma indecomposable_curve_point (g : E 1%N -> E n) (a : R) :
  curve g a a = 0.
Proof.
have e := indecomposable_curve_add g a a a.
by apply/eqP; move/eqP: e; rewrite -subr_eq0 addrK.
Qed.

(** Source for [indecomposable_curve_constant]: g#[a, b] = 0 if g is
    constant on [a, b], by 4.1.15, p. 373, and M(k#[a, b]) <=
    Lip(k) |b - a| = 0 for the constant map k, 4.1.14, p. 371. *)
Lemma indecomposable_curve_constant (g : E 1%N -> E n) (a b : R) :
  a <= b -> LocLip 1%N n g ->
  (forall t, a <= t <= b -> g (emb t) = g (emb a)) -> curve g a b = 0.
Proof.
move=> hab hg hc.
have hk : indecomposable_lipschitz (fun _ => g (emb a)) 0.
  by split=> // x y; rewrite subrr mul0r (real_seminorm_zero (hN n).1).
rewrite (indecomposable_curve_agree hab hg (indecomposable_lipschitz_local hk)
  hc).
apply: current_mass_zero_implies_zero; apply/eqP.
rewrite eq_le current_mass_nonnegative andbT.
by have := indecomposable_curve_mass a b hk; rewrite mul0r.
Qed.
End IndecomposableCurveCurrent.
