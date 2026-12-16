(** do Carmo, Riemannian Geometry (1992), Chapter 7, Definition
    2.4. The distance is the infimum of lengths of piecewise
    differentiable curves with the prescribed endpoints. This
    module uses the induced Euclidean tensor on an embedded manifold. *)
From mathcomp Require Import all_boot all_order all_algebra boolp lra
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground
  ExtendedRealOrderTopology ExtendedRealBounds LipschitzUP LipschitzBasic
  RealNormUP NormMetric NormMetricScaleContinuity NormClassOneUP NormRegularity NormClassOneCompactLipschitz
  RiemannianCurveCost.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PiecewiseCurveDistance.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation EM := (inner_metric_space hP).
Local Notation RM := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation Lip := (@is_metric_lipschitz R [the metricType R of RM] [the metricType R of EM]).

(** Source for [carmo_piecewise_curve]: Chapter 7, Definition 2.4,
    the finite partition into differentiable pieces. The constructors
    supply one piece or join two adjacent nondegenerate intervals. *)
Inductive carmo_piecewise_curve (P : R -> R -> Prop) : R -> R -> Prop :=
| carmo_curve_one_piece a b : a < b -> P a b -> carmo_piecewise_curve P a b
| carmo_curve_join a b c : carmo_piecewise_curve P a b -> carmo_piecewise_curve P b c ->
    carmo_piecewise_curve P a c.

(** Source for [carmo_piecewise_curve_nonempty_interval]: the finite
    partition has strictly ordered endpoints in the competitors of
    Chapter 7, Definition 2.4. *)
Lemma carmo_piecewise_curve_nonempty_interval P a b : carmo_piecewise_curve P a b -> a < b.
Proof. by elim=> [u v huv _ | u v w _ h1 _ h2]; last exact: lt_trans h1 h2. Qed.

(** Source for [carmo_class_one_piece]: the class-one interpretation
    of the differentiable pieces in Chapter 7, Definition 2.4 for a
    class-one embedded manifold. The parameter map extends across both
    ends of an individual piece. *)
Definition carmo_class_one_piece (C : RM -> EM) a b :=
  exists U : set R^o, (forall t, a <= t <= b -> U t) /\ norm_class_one abs N U C.

(** Source for [carmo_smooth_piece]: the smooth convention of
    Chapter 7, Definition 2.4 for smooth embedded manifolds. *)
Definition carmo_smooth_piece (C : RM -> EM) a b :=
  exists U : set R^o, (forall t, a <= t <= b -> U t) /\ norm_class_all_orders hAbs hN U C.

(** Source for [carmo_piecewise_distance]: the infimum in Chapter 7,
    Definition 2.4 for the induced Euclidean tensor. The parameter
    P selects the regularity of each piece. The integral of the
    ambient speed agrees with the length for this induced tensor. *)
Definition carmo_piecewise_distance (P : (RM -> EM) -> R -> R -> Prop)
    (M : set EM) (x y : EM) : \bar R :=
  extended_real_inf [set z | exists (C : RM -> EM) (a b : R),
    carmo_piecewise_curve (P C) a b /\
    (forall t, a <= t <= b -> M (C t)) /\ C a=x /\ C b=y /\
    z=riemannian_curve_cost (fun _ => @euclidean_inner_product R n) C a b].

(** Source for [carmo_class_one_piece_lipschitz]: a differentiable
    piece on the compact parameter interval of Chapter 7, Definition
    2.4 has a finite Lipschitz bound. *)
Lemma carmo_class_one_piece_lipschitz (C : RM -> EM) a b :
  carmo_class_one_piece C a b -> Lip `[a,b] C.
Proof.
move=> [U [hU hClass]].
have hDomain : (`[a,b] : set R^o) `<=` U.
  by move=> t; rewrite /mkset in_itv=> ht; exact: hU t ht.
pose inc := fun t : RM => (t : real_norm_metric_space hAbs).
have hInc : continuous inc.
  apply: (@metric_fixed_lipschitz_continuous R [the metricType R of RM]
    [the metricType R of real_norm_metric_space hAbs] inc 1 ler01).
  by move=> t u; rewrite /inc real_norm_metric_distanceE real_line_metric_distanceE mul1r.
have hImage : inc @` (`[a,b] : set RM) = (`[a,b] : set (real_norm_metric_space hAbs)).
  apply/seteqP; split; first by move=> z [t ht <-].
  by move=> z hz; exists z.
have hCompact : @compact (real_norm_metric_space hAbs) `[a,b].
  rewrite -hImage.
  exact: continuous_compact (continuous_subspaceT hInc) (@segment_compact R a b).
have [L [hL [hL0 hBound]]] := @norm_class_one_compact_lipschitz R R^o (R_n R n)
  abs N hAbs hN U `[a,b] C hClass hDomain hCompact.
exists L; split=> //; by split.
Qed.

(** Source for [carmo_adjacent_piece_lipschitz]: the pieces of the
    same curve join at their common parameter. A finite subdivision
    in Chapter 7, Definition 2.4 therefore gives an interval
    Lipschitz bound with no uniform bound required beforehand. *)
Lemma carmo_adjacent_piece_lipschitz (C : RM -> EM) a b c :
  Lip `[a,b] C -> Lip `[b,c] C -> a <= b -> b <= c -> Lip `[a,c] C.
Proof.
move=> [L [hL hLC]] [K [hK hKC]] hab hbc.
pose J := Num.max L K.
have hLJ : L <= J by rewrite /J le_max lexx.
have hKJ : K <= J by rewrite /J le_max lexx orbT.
have hJ : 0 < J := lt_le_trans hL hLJ.
have hLeft (t u : RM) : a <= t <= b -> a <= u <= b -> mdist (C t) (C u) <= J* `|t-u|.
  move=> ht hu; apply: le_trans _ (ler_wpM2r (normr_ge0 _) hLJ).
  apply: hLC.2; by rewrite /mkset in_itv.
have hRight (t u : RM) : b <= t <= c -> b <= u <= c -> mdist (C t) (C u) <= J* `|t-u|.
  move=> ht hu; apply: le_trans _ (ler_wpM2r (normr_ge0 _) hKJ).
  apply: hKC.2; by rewrite /mkset in_itv.
have hOrdered (t u : RM) : a <= t <= c -> a <= u <= c -> t <= u ->
    mdist (C t) (C u) <= J* `|t-u|.
  move=> /andP [hat htc] /andP [hau huc] htu.
  case: (leP u b)=> hub.
    apply: hLeft; by rewrite ?hat ?hau ?hub ?(le_trans htu hub).
  case: (leP b t)=> hbt.
    apply: hRight; by rewrite ?hbt ?htc ?huc ?(le_trans hbt htu).
  have htb := ltW hbt.
  have hbu := ltW hub.
  have h1 : a <= t <= b by rewrite hat htb.
  have h2 : a <= b <= b by rewrite hab lexx.
  have h3 : b <= b <= c by rewrite lexx hbc.
  have h4 : b <= u <= c by rewrite hbu huc.
  apply: le_trans (metric_triangle (C t) (C b) (C u)) _.
  apply: le_trans (lerD (hLeft t b h1 h2) (hRight b u h3 h4)) _.
  rewrite -mulrDr.
  have he : `|t-b|+`|b-u|=`|t-u|.
    rewrite (distrC t b) (distrC b u) (distrC t u) !ger0_norm ?subr_ge0 //; lra.
  by rewrite he.
exists J; split=> //; split; first exact: ltW hJ.
move=> t u; rewrite /mkset !in_itv => ht hu.
case: (leP t u)=> htu; first exact: hOrdered t u ht hu htu.
by rewrite metric_sym real_line_metric_distanceE distrC; exact: hOrdered u t hu ht (ltW htu).
Qed.

(** Source for [carmo_piecewise_class_one_lipschitz]: induction over
    the pieces of a competitor in Chapter 7, Definition 2.4. *)
Lemma carmo_piecewise_class_one_lipschitz (C : RM -> EM) a b :
  carmo_piecewise_curve (carmo_class_one_piece C) a b -> Lip `[a,b] C.
Proof.
elim=> [u v _ hOne | u v w hL hFirst hR hSecond].
- exact: carmo_class_one_piece_lipschitz hOne.
- exact: carmo_adjacent_piece_lipschitz hFirst hSecond
    (ltW (carmo_piecewise_curve_nonempty_interval hL))
    (ltW (carmo_piecewise_curve_nonempty_interval hR)).
Qed.
End PiecewiseCurveDistance.
