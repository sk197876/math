(** Federer (1969), 4.2.25, p. 421: the currents f#[a, b] for
    Lipschitzian maps f : R -> R^n.  Supporting file.

    The assertion (d) of p. 421 concerns f#[0, M(T)] for maps
    f : R -> R^n with Lip(f) <= 1.  Here
      [indecomposable_path] f a b = g#[a, b],   g = f o p,
    where p : R^1 -> R is the coordinate of 2.6.5, p. 119, and g#[a, b]
    is [indecomposable_curve] of IndecomposableCurveCurrent.v.  For f
    with Lip(f) <= L the file proves
      d f#[a, b] = delta_f(b) - delta_f(a),    M(f#[a, b]) <= L |b - a|,
      f#[a, b] + f#[b, c] = f#[a, c],         f#[a, a] = 0,
      f#[a, b] depends only on f|[a, b],       spt f#[a, b] c f([a, b]),
      f#[a, b] belongs to I_1(R^n),
      (f o tau_c)#[a, b] = f#[a + c, b + c]    for tau_c(t) = t + c,
      h#(f#[a, b]) = (h o f)#[a, b]            for Lipschitzian h,
      f#[a, b] = [f(a), f(b)]                  for affine f,
    by 4.1.8, 4.1.11, 4.1.14, 4.1.15 and 4.1.24. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom AffineMaps RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  EuclideanOneNormDifferential LipschitzUP LipschitzBasic
  MetricLocalLipschitzComposition SmoothCompactSet CurrentSpaces
  CurrentBoundary CurrentDirac CurrentSupportGeometry CurrentMassSealed
  FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzComposition
  RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  IndecomposableCurveSegment IndecomposableCurveCurrent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurvePath.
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
Local Notation curve g a b := (@indecomposable_curve R h2 n g a b).

(** Source for [indecomposable_path]: the current f#[a, b] of Federer
    4.2.25, p. 421, for f : R -> R^n, namely (f o p)#[a, b] with the
    coordinate p : R^1 -> R of 2.6.5, p. 119.  Definition. *)
Definition indecomposable_path (f : R -> E n) (a b : R) : C n 1%N :=
  curve (fun x => f (prj x)) a b.

Local Notation path := indecomposable_path.

(** Source for [indecomposable_path_lipschitz]: Lip(f) <= L for
    f : R -> R^n, Federer 2.2.7, p. 63, as in "Lip(f) <= 1" in 4.2.25,
    p. 421.  Definition. *)
Definition indecomposable_path_lipschitz (f : R -> E n) (L : R) : Prop :=
  0 <= L /\ forall s t, N n (f s - f t) <= L * `|s - t|.

Local Notation plip := indecomposable_path_lipschitz.

(** Source for [indecomposable_project_norm]: |x - y| = |p(x) - p(y)|
    on R^1, Federer 2.6.5, p. 119. *)
Lemma indecomposable_project_norm (x y : E 1%N) :
  N 1%N (x - y) = `|prj x - prj y|.
Proof.
by rewrite euclidean_one_norm_coordinate /euclidean_one_project !ffunE.
Qed.

(** Source for [indecomposable_path_curve_lipschitz]: Lip(f o p) =
    Lip(f), Federer 2.2.7, p. 63, and 2.6.5, p. 119. *)
Lemma indecomposable_path_curve_lipschitz (f : R -> E n) (L : R) :
  plip f L -> indecomposable_lipschitz (fun x => f (prj x)) L.
Proof.
move=> [hL hf]; split=> // x y.
by rewrite indecomposable_project_norm; exact: hf.
Qed.

(** Source for [indecomposable_path_local]: f o p is locally
    Lipschitzian, Federer 2.2.7, p. 64. *)
Lemma indecomposable_path_local (f : R -> E n) (L : R) :
  plip f L -> LocLip 1%N n (fun x => f (prj x)).
Proof.
move=> hf.
exact: indecomposable_lipschitz_local (indecomposable_path_curve_lipschitz hf).
Qed.

(** Source for [indecomposable_path_boundary]: d f#[a, b] =
    delta_f(b) - delta_f(a), Federer 4.1.14, p. 371, with 4.1.8,
    p. 362. *)
Lemma indecomposable_path_boundary (f : R -> E n) (L a b : R) :
  plip f L -> bd n 0%N (path f a b) = delta n (f b) - delta n (f a).
Proof.
move=> hf; rewrite /indecomposable_path.
rewrite (@indecomposable_curve_boundary R h2 n _ a b
  (indecomposable_path_local hf)).
by rewrite !euclidean_one_embedK.
Qed.

(** Source for [indecomposable_path_mass]: M(f#[a, b]) <= L |b - a| if
    Lip(f) <= L, Federer 4.1.14, p. 371. *)
Lemma indecomposable_path_mass (f : R -> E n) (L a b : R) :
  plip f L -> (M n 1%N (path f a b) <= (L * `|b - a|)%:E)%E.
Proof.
move=> hf.
exact: (@indecomposable_curve_mass R h2 n _ L a b
  (indecomposable_path_curve_lipschitz hf)).
Qed.

(** Source for [indecomposable_path_add]: f#[a, b] + f#[b, c] =
    f#[a, c], Federer 4.1.11, p. 365, and 4.1.14, p. 371. *)
Lemma indecomposable_path_add (f : R -> E n) (a b c : R) :
  path f a b + path f b c = path f a c.
Proof. exact: (@indecomposable_curve_add R h2 n _ a b c). Qed.

(** Source for [indecomposable_path_point]: f#[a, a] = 0, Federer
    4.1.11, p. 365. *)
Lemma indecomposable_path_point (f : R -> E n) (a : R) : path f a a = 0.
Proof. exact: (@indecomposable_curve_point R h2 n _ a). Qed.

(** Source for [indecomposable_path_agree]: f#[a, b] depends only on
    f|[a, b], Federer 4.1.15, p. 373. *)
Lemma indecomposable_path_agree (f g : R -> E n) (L L' a b : R) :
  a <= b -> plip f L -> plip g L' ->
  (forall t, a <= t <= b -> f t = g t) -> path f a b = path g a b.
Proof.
move=> hab hf hg he.
apply: (@indecomposable_curve_agree R h2 n _ _ a b hab
  (indecomposable_path_local hf) (indecomposable_path_local hg)).
by move=> t ht; rewrite euclidean_one_embedK; exact: he.
Qed.

(** Source for [indecomposable_path_support]: spt f#[a, b] c f([a, b]),
    Federer 4.1.14, p. 371. *)
Lemma indecomposable_path_support (f : R -> E n) (L a b : R) :
  a <= b -> plip f L ->
  spt n 1%N (path f a b) `<=` [set f t | t in [set t | a <= t <= b]].
Proof.
move=> hab hf y hy.
have [t ht <-] := @indecomposable_curve_support R h2 n _ a b hab
  (indecomposable_path_local hf) y hy.
by exists t=> //; rewrite euclidean_one_embedK.
Qed.

(** Source for [indecomposable_path_integral]: f#[a, b] belongs to
    I_1(R^n), Federer 4.1.24, p. 380. *)
Lemma indecomposable_path_integral (f : R -> E n) (L a b : R) :
  plip f L -> @is_integral_current R h2 n (Fu n) (hFu n) 1%N (path f a b).
Proof.
move=> hf.
exact: (@indecomposable_curve_integral R h2 n _ a b
  (indecomposable_path_local hf)).
Qed.

(** Source for [indecomposable_path_constant]: f#[a, b] = 0 if f is
    constant on [a, b], Federer 4.1.14, p. 371, and 4.1.15, p. 373. *)
Lemma indecomposable_path_constant (f : R -> E n) (L a b : R) :
  a <= b -> plip f L -> (forall t, a <= t <= b -> f t = f a) ->
  path f a b = 0.
Proof.
move=> hab hf hc.
apply: (@indecomposable_curve_constant R h2 n _ a b hab
  (indecomposable_path_local hf)).
by move=> t ht; rewrite !euclidean_one_embedK; exact: hc.
Qed.

(** Source for [indecomposable_path_compose]: h#(f#[a, b]) =
    (h o f)#[a, b], Federer 4.1.14, p. 371. *)
Lemma indecomposable_path_compose (f : R -> E n) (h : E n -> E n)
    (L a b : R) (hf : plip f L) (hh : LocLip n n h) hT :
  Push n n 1%N h hh (path f a b) hT = path (fun t => h (f t)) a b.
Proof.
have hg := indecomposable_path_local hf.
move: hT; rewrite /indecomposable_path.
rewrite (@indecomposable_curve_value R h2 n _ a b hg (hSegFlat a b))=> hT.
have e := @current_flat_lipschitz_pushforward_composition R h2 1%N n n 1%N
  (Fu 1%N) (Fu n) (Fu n) (hFu 1%N) (hFu n) (hFu n) (fun x => f (prj x)) h
  (fun _ _ => Logic.I) (fun _ _ => Logic.I) hg hh
  (seg 1%N (emb a) (emb b)) (hSegFlat a b).
rewrite (Prop_irrelevance hT (proj1
  (@CurrentFlatLipschitzPushforward.laws R h2 1%N n 1%N (Fu 1%N) (Fu n)
    (hFu 1%N) (hFu n) (fun x => f (prj x)) (fun _ _ => Logic.I) hg
    (seg 1%N (emb a) (emb b)) (hSegFlat a b)))) -e.
by symmetry; apply: indecomposable_curve_value.
Qed.

(** Source for [indecomposable_path_shift]: (f o tau_c)#[a, b] =
    f#[a + c, b + c] for the translation tau_c(t) = t + c, Federer
    4.1.14, p. 371, and 4.1.11, p. 366. *)
Lemma indecomposable_path_shift (f : R -> E n) (L a b c : R) :
  plip f L -> path (fun t => f (t + c)) a b = path f (a + c) (b + c).
Proof.
move=> hf.
have hg := indecomposable_path_local hf.
pose A := fun x : E 1%N => x + emb c.
have hA : is_affine_map A.
  move=> v w s t hst.
  by rewrite /A !scalerDr addrACA -scalerDl hst scale1r.
have hAL : LocLip 1%N 1%N A.
  apply: metric_lipschitz_is_local; exists 1; split; first exact: ltr01.
  split; first exact: ler01.
  move=> x y _ _; rewrite !real_norm_metric_distanceE /A.
  by rewrite opprD addrACA subrr addr0 mul1r.
have eA (t : R) : A (emb t) = emb (t + c).
  by apply/ffunP=> i; rewrite /A !ffunE.
have e1 : (fun x => f (prj x + c)) = (fun x => (fun y => f (prj y)) (A x)).
  by apply: funext=> x; rewrite /A /euclidean_one_project !ffunE.
rewrite /indecomposable_path /= e1.
have hc := @current_flat_lipschitz_pushforward_composition R h2 1%N 1%N n 1%N
  (Fu 1%N) (Fu 1%N) (Fu n) (hFu 1%N) (hFu 1%N) (hFu n) A
  (fun x => f (prj x)) (fun _ _ => Logic.I) (fun _ _ => Logic.I) hAL hg
  (seg 1%N (emb a) (emb b)) (hSegFlat a b).
rewrite (@indecomposable_curve_value R h2 n _ a b
  (@metric_local_lipschitz_composition R (MT 1%N) (MT 1%N) (MT n)
    (Fu 1%N) (Fu 1%N) A (fun x => f (prj x)) (fun _ _ => Logic.I) hAL hg)
  (hSegFlat a b)) hc.
rewrite (@indecomposable_curve_value R h2 n _ (a + c) (b + c) hg
  (hSegFlat (a + c) (b + c))).
apply: current_flat_lipschitz_pushforward_congruence.
rewrite (@indecomposable_segment_affine R h2 1%N 1%N A hA (emb a) (emb b)).
by rewrite !eA.
Qed.

(** Source for [indecomposable_path_affine]: f#[a, b] = [f(a), f(b)]
    for the affine map f(t) = p + t q, Federer 4.1.11, p. 366. *)
Lemma indecomposable_path_affine (p q : E n) (a b : R) :
  path (fun t => p + t *: q) a b = seg n (p + a *: q) (p + b *: q).
Proof.
have hf : plip (fun t => p + t *: q) (N n q).
  split; first exact: (real_seminorm_nonnegative (hN n).1 q).
  move=> s t; rewrite opprD addrACA subrr add0r -scalerBl.
  by rewrite (real_seminorm_scale (hN n).1) mulrC.
have hA : is_affine_map (fun x : E 1%N => p + prj x *: q).
  move=> v w s t hst.
  have e (c u : R) : c *: (u : R^o) = c * u by [].
  rewrite /euclidean_one_project !ffunE !e.
  by rewrite !scalerDr addrACA -scalerDl hst scale1r !scalerA scalerDl.
rewrite /indecomposable_path.
rewrite (@indecomposable_curve_value R h2 n _ a b
  (indecomposable_path_local hf) (hSegFlat a b)).
rewrite (@indecomposable_segment_affine R h2 1%N n _ hA (emb a) (emb b)).
by rewrite !euclidean_one_embedK.
Qed.
End IndecomposableCurvePath.
