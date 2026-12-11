(** Federer (1969), 4.2.9, p. 407: the L^n null set of translations that
    are excluded in the proof of (8) and (9):

      "If dT is a (integral) polyhedral chain, then W''_(n-m) x spt dT
      is contained in the union of a countable family of n - 1
      dimensional affine subspaces of R^n x R^n, hence
      R^n /\ {eta : W''_(n-m) /\ tau_eta(spt dT) <> 0}
      = {x - y : (x, y) in W''_(n-m) x spt dT} has L^n measure 0."

    The same holds for T and W''_(n-m-1) in the proof of (9).  For a
    polyhedral chain B of degree p < n, spt B lies in finitely many sets
    b + span{w_1, ..., w_p}, the affine spans of the simplexes of B
    (4.1.22, p. 379, and the support of a simplex, 4.1.32, p. 392), and
    W''_(n-p-1) = {x : u_p(x) = 0} = {x : card{i : x_i even} >= p + 1}
    (4.2.5, p. 402, and 4.2.6, p. 403).  For an injective map iota from
    {0, ..., p} to the coordinate indices, integers z_k and such a set
    b + span{w_k}, the translations a with (y + a)_(iota k) = 2 z_k for
    some y in b + span{w_k} form a translate of the image of the linear
    map f of R^n which replaces the coordinates x_(iota k) by 0 and adds
    sum_(k < p) x_(iota k) w_k.  Since f annihilates the unit vector of
    the coordinate iota(p), det f = 0, so the image of f is L^n null
    (2.7.16, p. 134).  These images play the part of Federer's affine
    subspaces of R^n x R^n mapped by (x, y) |-> x - y; the countable
    family is indexed by the plane, iota and z. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerConvex SmoothCompactSet
  TopologicalGroupUP GeneratedAdditiveSubgroupUP GeneratedLinearSubspaceUP
  CurrentSpaces CurrentSupportGeometry CurrentSupportLinearUnion
  OrientedSimplexCurrentSealed OrientedSimplexHullSupport
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  PolyhedralFullSimplex MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic EuclideanLebesgueDimensions EuclideanLebesgueTranslation
  EuclideanLinearMaps EuclideanLebesgueDeterminant CubicalSkeletonParity
  CubicalSkeleton CubicalRetraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [deformation_zmod_shuffle]: supporting identity
    a - a0 + (s - s0) = (b + s + a) - (b + s0 + a0) in an abelian
    group, for the null set of Federer 4.2.9, p. 407. *)
Lemma deformation_zmod_shuffle (V : zmodType) (a a0 b s s0 : V) :
  a - a0 + (s - s0) = b + s + a - (b + s0 + a0).
Proof.
rewrite -[b + s + a]addrA -[b + s0 + a0]addrA [b + (s + a)]addrC addrKA.
by rewrite [s + a]addrC [s0 + a0]addrC opprD addrACA.
Qed.

(** Source for [deformation_scale_real]: supporting identity
    c . r = c r for the real line R^o regarded as a vector space, used
    in coordinate computations for Federer 4.2.9, p. 407. *)
Lemma deformation_scale_real (R : realType) (c r : R) :
  c *: (r : R^o) = c * r.
Proof. by []. Qed.

Section DeformationPlaneMap.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).

(** Source for [deformation_plane_map]: supporting map for the null set
    of Federer 4.2.9, p. 407: f(x) = (x with the coordinates
    x_(iota k), k <= p, replaced by 0) + sum_(k < p) x_(iota k) w_k; its
    image is the set of differences x - y with x_(iota k) = 0 for all k
    and y in span{w_k}. *)
Definition deformation_plane_map p (iota : 'I_p.+1 -> 'I_n)
    (w : 'I_p -> X) (x : X) : X :=
  [ffun i => if [exists k, iota k == i] then 0 else x i] +
  \sum_(k < p) x (iota (widen_ord (leqnSn p) k)) *: w k.

(** Source for [deformation_plane_map_is_linear]: supporting lemma for
    Federer 4.2.9, p. 407: the map [deformation_plane_map] is linear. *)
Lemma deformation_plane_map_is_linear p iota w :
  linear (@deformation_plane_map p iota w).
Proof.
move=> c x y; rewrite /deformation_plane_map.
have -> : [ffun i => if [exists k, iota k == i] then 0
    else (c *: x + y) i] =
  c *: [ffun i => if [exists k, iota k == i] then 0 else x i] +
  [ffun i => if [exists k, iota k == i] then 0 else y i].
  apply/ffunP=> i; rewrite !ffunE.
  by case: ifP=> _; rewrite ?ffunE ?scaler0 ?addr0.
have -> : \sum_(k < p) (c *: x + y) (iota (widen_ord (leqnSn p) k)) *: w k
  = c *: \sum_(k < p) x (iota (widen_ord (leqnSn p) k)) *: w k +
    \sum_(k < p) y (iota (widen_ord (leqnSn p) k)) *: w k.
  rewrite scaler_sumr -big_split /=; apply: eq_bigr=> k _.
  by rewrite !ffunE scalerDl scalerA.
by rewrite scalerDr addrACA.
Qed.

HB.instance Definition _ p iota w :=
  GRing.isLinear.Build R X X *:%R (@deformation_plane_map p iota w)
    (@deformation_plane_map_is_linear p iota w).

(** Source for [deformation_plane_map_unit]: supporting lemma for
    Federer 4.2.9, p. 407: f annihilates the unit vector of the
    coordinate iota(p), so f is not univalent. *)
Lemma deformation_plane_map_unit p (iota : 'I_p.+1 -> 'I_n) w :
  injective iota ->
  deformation_plane_map iota w [ffun l => if l == iota ord_max then 1 else 0]
  = 0.
Proof.
move=> hi; rewrite /deformation_plane_map.
have -> : [ffun i => if [exists k, iota k == i] then 0 else
    [ffun l => if l == iota ord_max then 1 else 0] i] = 0 :> X.
  apply/ffunP=> i; rewrite !ffunE; case: ifP=> // hex.
  case: eqP=> // hie; exfalso; move/negbT: hex; rewrite negb_exists.
  by move=> /forallP /(_ ord_max); rewrite hie eqxx.
rewrite add0r big1 // => k _; rewrite ffunE.
case: eqP=> [/hi hk|]; last by rewrite scale0r.
by move: (ltn_ord k); rewrite -[X in (X < _)%N]/(nat_of_ord
  (widen_ord (leqnSn p) k)) hk /= ltnn.
Qed.

(** Source for [deformation_plane_image_null]: the image of f is an
    L^n null set: "In case det f = 0, im f is a proper subspace of R^n,
    hence has L^n measure 0", Federer 2.7.16, p. 134, as used in 4.2.9,
    p. 407. *)
Lemma deformation_plane_image_null p (iota : 'I_p.+1 -> 'I_n) w :
  injective iota ->
  @euclidean_lebesgue_measure R n
    [set deformation_plane_map iota w x | x in [set: X]] = 0.
Proof.
move=> hi.
have hd : euclidean_det (deformation_plane_map iota w) = 0.
  apply/eqP; apply: contraT=> hd.
  have hinj := (euclidean_det_injective (deformation_plane_map iota w)).1 hd.
  have h0 := deformation_plane_map_unit w hi.
  rewrite -(linear0 (deformation_plane_map iota w)) in h0.
  have /ffunP /(_ (iota ord_max)) := hinj _ _ h0.
  by rewrite !ffunE eqxx => /eqP; rewrite oner_eq0.
have := euclidean_lebesgue_linear_image (deformation_plane_map iota w)
  [set: X].
by rewrite hd normr0 mul0e.
Qed.

(** Source for [deformation_plane_set_null]: for injective iota the
    translations a with (y + a)_(iota k) = c_k (k <= p) for some y in
    b + span{w_1, ..., w_p} form an L^n null set; they lie in a translate
    of the image of f, which is L^n null (2.7.16, pp. 134-135), as used
    in Federer 4.2.9, p. 407. *)
Lemma deformation_plane_set_null p (iota : 'I_p.+1 -> 'I_n) (b : X)
    (w : 'I_p -> X) (c : 'I_p.+1 -> R) :
  injective iota ->
  @euclidean_lebesgue_measure R n
    [set a | exists t : 'I_p -> R,
      forall k, (b + \sum_(l < p) t l *: w l + a) (iota k) = c k] = 0.
Proof.
move=> hi; have hm := euclidean_lebesgue_is_measure R n.
set S := [set a | _].
have [[a0 [t0 ht0]]|hne] := pselect (exists a0, S a0); last first.
  have -> : S = set0.
    by apply/seteqP; split=> a // ha; apply: hne; exists a.
  exact: measure_empty hm.
pose F := [set deformation_plane_map iota w x | x in [set: X]].
apply: (@measure_null_subset R X _ hm S [set a0 + y | y in F]); last first.
  rewrite euclidean_lebesgue_translation.
  exact: deformation_plane_image_null.
move=> a [t ht].
have [d hdE] : exists d : X, d = (b + \sum_(l < p) t l *: w l + a) -
    (b + \sum_(l < p) t0 l *: w l + a0) by eexists.
have hd k : d (iota k) = 0.
  by rewrite hdE cubical_coordinate_subE ht ht0 subrr.
have hda : d = a - a0 + \sum_(l < p) (t l - t0 l) *: w l.
  rewrite hdE; have -> : \sum_(l < p) (t l - t0 l) *: w l =
      \sum_(l < p) t l *: w l - \sum_(l < p) t0 l *: w l.
    by rewrite -sumrB; apply: eq_bigr=> l _; rewrite scalerBl.
  by symmetry; exact: deformation_zmod_shuffle.
pose e l : X := [ffun i => if i == iota (widen_ord (leqnSn p) l) then 1
  else 0].
have hwk k l :
    e l (iota (widen_ord (leqnSn p) k)) = if k == l then 1 else 0.
  rewrite ffunE; case: eqP=> [/hi /(congr1 val) /= /val_inj ->|hkl];
    first by rewrite eqxx.
  by case: eqP=> // hkl'; exfalso; apply: hkl; rewrite hkl'.
have [x hx] : exists x : X,
    x = d + \sum_(l < p) (t0 l - t l) *: e l by eexists.
exists (a - a0); last by rewrite addrC subrK.
exists x => //; rewrite /deformation_plane_map.
have -> : [ffun i => if [exists k, iota k == i] then 0 else x i] = d.
  apply/ffunP=> i; rewrite ffunE; case: ifP=> [/existsP [k /eqP <-]|hex].
    by rewrite hd.
  rewrite hx ffunE sum_ffunE big1 ?addr0 // => l _; rewrite !ffunE.
  case: eqP=> [hil|]; last by rewrite ?scaler0 ?mulr0.
  by move/negbT: hex; rewrite negb_exists=> /forallP /(_ (widen_ord
    (leqnSn p) l)); rewrite -hil eqxx.
have -> : \sum_(k < p) x (iota (widen_ord (leqnSn p) k)) *: w k =
    \sum_(k < p) (t0 k - t k) *: w k.
  apply: eq_bigr=> k _; congr (_ *: _).
  rewrite hx ffunE hd add0r sum_ffunE (bigD1 k) //= ffunE hwk eqxx.
  rewrite deformation_scale_real mulr1 big1 ?addr0 // => l hlk.
  by rewrite ffunE hwk eq_sym (negbTE hlk) deformation_scale_real mulr0.
rewrite hda -addrA -big_split /= big1 ?addr0 // => l _.
by rewrite -scalerDl addrA subrK subrr scale0r.
Qed.

End DeformationPlaneMap.

Section DeformationNullTranslations.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation u := (@cubical_retraction_weight R n).

(** Source for [deformation_plane_cover]: supporting set for Federer
    4.2.9, p. 407: the union of the finitely many sets
    b + span{w_1, ..., w_p} with (b, w) in s, which contain spt dT and
    spt T when these are polyhedral chains. *)
Definition deformation_plane_cover p (s : seq (X * {ffun 'I_p -> X})) :
    set X :=
  [set x | exists2 bw, bw \in s &
    exists t : 'I_p -> R, x = bw.1 + \sum_(k < p) t k *: bw.2 k].

(** Source for [deformation_plane_translations_null]: the translations
    a such that tau_a(Y) meets W''_(n-p-1) = {u_p = 0} form an L^n null
    set when Y is contained in finitely many sets b + span{w_1, ..., w_p}
    and p < n: "{x - y : (x, y) in W''_(n-m) x spt dT} has L^n measure
    0", Federer 4.2.9, p. 407, with W''_(n-p-1) described in 4.2.5,
    p. 402, and 4.2.6, p. 403. *)
Lemma deformation_plane_translations_null p (s : seq (X * {ffun 'I_p -> X})) :
  (p < n)%N ->
  Leb [set a | exists2 y, deformation_plane_cover s y & u p (y + a) = 0] = 0.
Proof.
move=> hp; have hm := euclidean_lebesgue_is_measure R n.
pose J := (nat * {ffun 'I_p.+1 -> 'I_n} * {ffun 'I_p.+1 -> int})%type.
pose bw0 : X * {ffun 'I_p -> X} := (0, [ffun => 0]).
pose E (q : J) : set X :=
  if injectiveb q.1.2 then
    [set a | exists t : 'I_p -> R, forall k,
      ((nth bw0 s q.1.1).1 + \sum_(l < p) t l *: (nth bw0 s q.1.1).2 l + a)
        (q.1.2 k) = 2 * (q.2 k)%:~R]
  else set0.
apply: (@measure_null_subset R X _ hm _ (\bigcup_(q in [set: J]) E q));
  last first.
  apply: (measure_null_countable_union hm (countableP _))=> -[[j iota] z] _.
  rewrite /E /=; case: injectiveP=> hi; last exact: measure_empty hm.
  exact: deformation_plane_set_null.
move=> a [_ [bw hbw [t ->]] hu].
set x := bw.1 + \sum_(k < p) t k *: bw.2 k + a in hu.
have hx : (p.+1 <= #|[pred i | cubical_even (x i)]|)%N.
  have : cubical_dual_skeleton n (n - p.+1) x.
    by rewrite (federer_4_2_6_weight_zero R hp).
  by rewrite federer_4_2_5_dual_skeleton /= subKn.
pose iota : {ffun 'I_p.+1 -> 'I_n} := [ffun k => enum_val (widen_ord hx k)].
have hi : injective iota.
  move=> k l; rewrite !ffunE=> /enum_val_inj /(congr1 val) /= hkl.
  exact: val_inj.
have hz k : exists z : int, x (iota k) = 2 * z%:~R.
  apply/cubical_evenP; rewrite [iota k]ffunE.
  by have := enum_valP (widen_ord hx k); rewrite inE.
have [zf hzf] := choice hz.
exists (index bw s, iota, [ffun k => zf k])=> //.
rewrite /E /=; have -> : injectiveb iota by exact/injectiveP.
by exists t=> k; rewrite nth_index // -/x hzf ffunE.
Qed.

End DeformationNullTranslations.

Section DeformationPolyhedralNull.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation polyhedral p T :=
  (@is_polyhedral_current R h2 n p Full hFull T).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation u := (@cubical_retraction_weight R n).

(** Source for [deformation_simplex_plane_support]: the support of the
    oriented simplex [v_0, ..., v_p] lies in v_0 + span{v_k - v_0}, a
    convex set containing the vertices (4.1.32, p. 392); supporting
    lemma for Federer 4.2.9, p. 407. *)
Lemma deformation_simplex_plane_support p (v : 'I_p.+1 -> X) :
  spt p (@OrientedSimplexCurrent.value R h2 n p v) `<=`
    deformation_plane_cover
      [:: (v ord0, [ffun k : 'I_p => v (lift ord0 k) - v ord0])].
Proof.
pose H := [set x : X | exists t : 'I_p -> R,
  x = v ord0 + \sum_(k < p) t k *: (v (lift ord0 k) - v ord0)].
have hH : is_inner_convex H.
  move=> x y [t ->] [t' ->] c _ _.
  exists (fun k => (1 - c) * t k + c * t' k).
  rewrite !scalerDr !scaler_sumr addrACA -scalerDl subrK scale1r.
  rewrite -big_split /=; congr (_ + _); apply: eq_bigr=> k _.
  by rewrite !scalerA -scalerDl.
have hV i : H (v i).
  case: (unliftP ord0 i)=> [k ->|->]; last first.
    by exists (fun _ => 0); rewrite big1 ?addr0 // => k _; rewrite scale0r.
  exists (fun l => if l == k then 1 else 0).
  rewrite (bigD1 k) //= eqxx scale1r big1 ?addr0; first by rewrite addrC subrK.
  by move=> l /negbTE ->; rewrite scale0r.
move=> x /(oriented_simplex_current_convex_support hH hV) [t ->].
exists (v ord0, [ffun k : 'I_p => v (lift ord0 k) - v ord0]).
  by rewrite inE.
by exists t; congr (_ + _); apply: eq_bigr=> k _; rewrite ffunE.
Qed.

(** Source for [deformation_polyhedral_plane_cover]: the support of a
    polyhedral chain lies in finitely many sets b + span{w_1, ..., w_p},
    since P_p(R^n) is spanned by the oriented simplexes (4.1.22,
    p. 379); supporting lemma for Federer 4.2.9, p. 407. *)
Lemma deformation_polyhedral_plane_cover p (B : C p) :
  polyhedral p B -> exists s : seq (X * {ffun 'I_p -> X}),
    spt p B `<=` deformation_plane_cover s.
Proof.
move=> [K hK].
pose Good (T : C p) := exists s : seq (X * {ffun 'I_p -> X}),
  spt p T `<=` deformation_plane_cover s.
have hSupport (c : R) (S T : C p) :
    spt p (c *: S + T) `<=` spt p S `|` spt p T.
  exact: current_support_linear_union.
have h0 x : ~ spt p (0 : C p) x.
  move=> hx.
  by have := current_support_zero_subset (smooth_compact_empty hNX Full) hx.
have hZero : Good 0 by exists [::]=> x /h0.
have hAdd : forall S T, Good S -> Good T -> Good (S + T).
  move=> S T [s hs] [s' hs']; exists (s ++ s')=> x.
  rewrite -[S]scale1r=> /hSupport [/hs|/hs'] [bw hbw ht];
    by exists bw=> //; rewrite mem_cat hbw ?orbT.
have hScale : forall c T, Good T -> Good (c *: T).
  move=> c T [s hs]; exists s=> x; rewrite -[c *: T]addr0.
  by move=> /hSupport [/hs //|/h0].
pose W := @Subspace R (C p) Good hZero hAdd hScale.
have hSub : is_subgroup (fun S T : C p => S + T) (fun T => - T) 0 Good.
  split; [exact: (hZero) | exact: (hAdd) | move=> T hT].
  by rewrite -scaleN1r; exact: (hScale (-1) T hT).
have hGen : @polyhedral_simplex_generators R h2 n p Full hFull K `<=` Good.
  move=> T [v [_ <-]]; rewrite polyhedral_full_simplex.
  by exists [:: (v ord0, [ffun k : 'I_p => v (lift ord0 k) - v ord0])];
    exact: deformation_simplex_plane_support.
have hInt : @integral_polyhedral_current_class R h2 n p Full hFull K `<=` W.
  exact: (generated_additive_subgroup_least
    (@integral_polyhedral_current_class_laws R h2 n p Full hFull K) hSub).
exact: (@generated_linear_subspace_least R (C p) _ _
  (@polyhedral_current_subspace_laws R h2 n p Full hFull K) W hInt B hK).
Qed.

(** Source for [deformation_polyhedral_bad_null]: for a polyhedral
    chain B of degree p, the translations a such that tau_a(spt B)
    meets W''_(n-p-1) = {u_p = 0} form an L^n null set: Federer 4.2.9,
    p. 407 ("hence ... has L^n measure 0"), for B = dT with p = m - 1
    and for B = T with p = m.  For p >= n the set is empty, since
    u_p = 1. *)
Lemma deformation_polyhedral_bad_null p (B : C p) :
  polyhedral p B ->
  Leb [set a | exists2 y, spt p B y & u p (y + a) = 0] = 0.
Proof.
move=> hB; have hm := euclidean_lebesgue_is_measure R n.
have [hp|hp] := ltnP p n; last first.
  have -> : [set a | exists2 y, spt p B y & u p (y + a) = 0] = set0.
    apply/seteqP; split=> a // [y _].
    by rewrite /cubical_retraction_weight ltnNge hp /= => /eqP;
      rewrite oner_eq0.
  exact: measure_empty hm.
have [s hs] := deformation_polyhedral_plane_cover hB.
apply: (@measure_null_subset R X _ hm _ _ _
  (deformation_plane_translations_null s hp)).
by move=> a [y /hs hy hu]; exists y.
Qed.

End DeformationPolyhedralNull.
