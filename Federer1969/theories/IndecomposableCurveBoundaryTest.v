(** Federer (1969), 4.2.25, p. 421: the boundary of a representation
    of a current by arcs without joins.  Supporting file.

    For an arc (f, L) of IndecomposableCurveMerge.v let e = f(L) and
    b = f(0); the arc is open if e != b.  By 4.1.7, p. 359,
      d f#[0, L] = delta_e - delta_b,
    so M(d f#[0, L]) <= 2 for open arcs and d f#[0, L] = 0 otherwise.
    Suppose that no end point of a member of a finite sequence s of
    arcs is the initial point of another member.  Then the end points
    of the open members and their initial points form disjoint finite
    sets.  A test function of 4.1.12, p. 368, equal to 1 on the first
    set and to -1 on the second, with values in [-1, 1], gives
      sum_(c in s) M(d c#) <= 2 card{open members}
        = (d sum_(c in s) c#)(phi) <= M(d sum_(c in s) c#).
    Together with M(f#[0, L]) <= L and M(T) = sum_c L_c this yields
      sum_(c in s) N(c#) <= N(T)   for T = sum_(c in s) c#,
    the additivity of N used in the combinatorial argument of p. 421.
    Every T in P_1(R^n) has such a representation
    (IndecomposableCurveMerge.v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  AlternatingZero CurrentCoefficientNorms CurrentZeroCovectorMaps
  SmoothCompactSet SmoothFunctionSupport CurrentSpaces CurrentBoundary
  CurrentPointEvaluation CurrentDirac DiracCurrentBounds
  CurrentSupportGeometry CurrentBoundedNeighbourhoodTest CurrentMassSealed
  CurrentMassBasic CurrentMassFiniteAlgebra CurrentGlobalComassBound
  CurrentGlobalComassSealed
  CurrentVariationSubadditive CurrentSliceFlatLength NormalCurrentsUP
  IntegralCurrentClassesUP PolyhedralCurrentUnion
  IndecomposableCurveSegment IndecomposableCurvePath
  IndecomposableCurveMerge.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurveBoundaryTest.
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
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation DT := (@current_test_space R h2 n Full hFull 0%N).
Local Notation action := (@current_value R h2 n Full hFull 0%N).
Local Notation ev := (@current_test_value R h2 n Full hFull 0%N).
Local Notation coef psi x := (zero_form_value (ev psi x)).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd T := (@current_boundary R h2 n 0%N Full hFull T).
Local Notation N1 T := (@current_normal_mass R h2 n Full hFull 1%N T).
Local Notation delta x := (@dirac_current R h2 n Full hFull x).
Local Notation tspt g := (@current_test_support R h2 n 0%N Full hFull g).
Local Notation path := (@indecomposable_path R h2 n).
Local Notation arc := ((R -> X) * R)%type.
Local Notation is_arc := (@indecomposable_arc R n).
Local Notation arcs := (@indecomposable_arcs R n).

(** Source for [indecomposable_arc_open]: the arc (f, L) is open if
    f(L) != f(0), Federer 4.2.25, p. 421 ("dT = 0 if and only if
    f(0) = f[M(T)]").  Definition. *)
Definition indecomposable_arc_open (c : arc) : bool := c.1 c.2 != c.1 0.

Local Notation open_arc := indecomposable_arc_open.

(** Source for [indecomposable_arc_ends]: the end points f(L) of the
    open members (f, L) of s, Federer 4.2.25, p. 421.  Definition. *)
Definition indecomposable_arc_ends (s : seq arc) : seq X :=
  [seq c.1 c.2 | c <- s & open_arc c].

(** Source for [indecomposable_arc_starts]: the initial points f(0)
    of the open members (f, L) of s, Federer 4.2.25, p. 421.
    Definition. *)
Definition indecomposable_arc_starts (s : seq arc) : seq X :=
  [seq c.1 0 | c <- s & open_arc c].

(** Source for [indecomposable_arc_separated]: no end point of a
    member of s is the initial point of another member, the property
    of a representation of minimal length in Federer 4.2.25, p. 421
    ([indecomposable_arc_family_minimal]).  Definition. *)
Definition indecomposable_arc_separated (s : seq arc) : Prop :=
  forall s1 c1 s2 c2 s3, s = s1 ++ c1 :: s2 ++ c2 :: s3 ->
    c1.1 c1.2 <> c2.1 0 /\ c2.1 c2.2 <> c1.1 0.

Local Notation ends := indecomposable_arc_ends.
Local Notation starts := indecomposable_arc_starts.
Local Notation separated := indecomposable_arc_separated.

(** Source for [indecomposable_points_split]: a point of the list
    g(c), c an open member of s, is g(c) for a member c at some
    position of s, for the end and initial points of 4.2.25, p. 421. *)
Lemma indecomposable_points_split (g : arc -> X) (s : seq arc) (x : X) :
  x \in [seq g c | c <- s & open_arc c] ->
  exists s1 c s2, [/\ s = s1 ++ c :: s2, open_arc c & x = g c].
Proof.
elim: s=> [|c s ih] //=.
case hc: (open_arc c)=> /=.
  rewrite in_cons=> /orP [/eqP ->|/ih [s1 [d [s2 [-> hd ->]]]]].
    by exists [::], c, s.
  by exists (c :: s1), d, s2.
move=> /ih [s1 [d [s2 [-> hd ->]]]].
by exists (c :: s1), d, s2.
Qed.

(** Source for [indecomposable_points_member]: the end and initial
    points of an open member of s belong to the lists of
    [indecomposable_arc_ends] and [indecomposable_arc_starts],
    Federer 4.2.25, p. 421. *)
Lemma indecomposable_points_member (s1 s2 : seq arc) (c : arc) :
  open_arc c ->
  c.1 c.2 \in ends (s1 ++ c :: s2) /\ c.1 0 \in starts (s1 ++ c :: s2).
Proof.
move=> hc; rewrite /indecomposable_arc_ends /indecomposable_arc_starts.
by rewrite !filter_cat !map_cat !mem_cat /= hc !in_cons !eqxx !orbT.
Qed.

(** Source for [indecomposable_separated_tail]: the tail of a
    separated sequence is separated, Federer 4.2.25, p. 421. *)
Lemma indecomposable_separated_tail (c : arc) (s : seq arc) :
  separated (c :: s) -> separated s.
Proof. by move=> h s1 c1 s2 c2 s3 e; apply: (h (c :: s1)); rewrite e. Qed.

(** Source for [indecomposable_ends_starts]: for a separated s the
    end points and the initial points of the open members form
    disjoint sets, Federer 4.2.25, p. 421. *)
Lemma indecomposable_ends_starts (s : seq arc) (x : X) :
  separated s -> x \in ends s -> x \in starts s -> False.
Proof.
elim: s=> [|c s ih] hs //.
have hs' := indecomposable_separated_tail hs.
rewrite /indecomposable_arc_ends /indecomposable_arc_starts /=.
case hc: (open_arc c)=> /=; last exact: ih hs'.
rewrite !in_cons=> /orP [/eqP ex|he] /orP [/eqP ex'|hb].
- by move: hc; rewrite /indecomposable_arc_open -ex -ex' eqxx.
- have [s2 [d [s3 [e _ ey]]]] := indecomposable_points_split hb.
  have e' : c :: s = [::] ++ c :: s2 ++ d :: s3 by rewrite e.
  have [h _] := hs [::] c s2 d s3 e'.
  by apply: h; rewrite -ex ey.
- have [s2 [d [s3 [e _ ey]]]] := indecomposable_points_split he.
  have e' : c :: s = [::] ++ c :: s2 ++ d :: s3 by rewrite e.
  have [_ h] := hs [::] c s2 d s3 e'.
  by apply: h; rewrite -ey ex'.
- exact: ih hs' he hb.
Qed.

(** Source for [indecomposable_test_difference]: (gamma - eta)(x) =
    gamma(x) - eta(x) for test functions of degree 0, read through
    delta_x, Federer 4.1.7, p. 359. *)
Lemma indecomposable_test_difference (g h : DT) (x : X) :
  coef (g - h) x = coef g x - coef h x.
Proof. by rewrite -!dirac_current_evaluation linearB. Qed.

(** Source for [indecomposable_test_outside]: a test function of
    degree 0 vanishes outside its support, Federer 4.1.1, p. 344
    (definition of spt). *)
Lemma indecomposable_test_outside (g : DT) (x : X) :
  ~ tspt g x -> coef g x = 0.
Proof.
move=> hx; apply: contra_notP hx=> hne; split=> //.
apply: subset_closure=> /= h0; apply: hne; rewrite h0.
by change (@current_zero_form_coefficient R n 0 = 0); exact: linear0.
Qed.

(** Source for [indecomposable_action_sum]: S(phi) for a finite sum
    S of currents, Federer 4.1.7, p. 356 (linearity). *)
Lemma indecomposable_action_sum (s : seq arc) (F : arc -> C 0%N)
    (g : DT) :
  action (\sum_(c <- s) F c) g = \sum_(c <- s) action (F c) g.
Proof.
change (current_point_evaluation g (\sum_(c <- s) F c) =
  \sum_(c <- s) current_point_evaluation g (F c)).
exact: linear_sum.
Qed.

(** Source for [indecomposable_action_difference]: (A - B)(phi) =
    A(phi) - B(phi), Federer 4.1.7, p. 356 (linearity). *)
Lemma indecomposable_action_difference (A B : C 0%N) (g : DT) :
  action (A - B) g = action A g - action B g.
Proof.
change (current_point_evaluation g (A - B) =
  current_point_evaluation g A - current_point_evaluation g B).
exact: linearB.
Qed.

(** Source for [indecomposable_boundary_sum]: d of a finite sum is the
    sum of the boundaries, Federer 4.1.7, p. 356. *)
Lemma indecomposable_boundary_sum (s : seq arc) (F : arc -> C 1%N) :
  bd (\sum_(c <- s) F c) = \sum_(c <- s) bd (F c).
Proof. exact: linear_sum. Qed.

(** Source for [indecomposable_dirac_difference_mass]:
    M(delta_x - delta_y) <= 2, Federer 4.1.7, p. 359. *)
Lemma indecomposable_dirac_difference_mass (x y : X) :
  (M 0%N (delta x - delta y) <= 2%:E)%E.
Proof.
apply: le_trans (current_mass_subadditive _ _) _.
rewrite current_mass_negate.
have [h1 _] := @dirac_current_finite_mass R h2 n Full hFull x Logic.I.
have [h3 _] := @dirac_current_finite_mass R h2 n Full hFull y Logic.I.
by have := leeD h1 h3; rewrite -EFinD.
Qed.

(** Source for [indecomposable_arc_boundary]: d f#[0, L] =
    delta_f(L) - delta_f(0) for an arc (f, L), Federer 4.2.25,
    p. 421, by 4.1.7, p. 359. *)
Lemma indecomposable_arc_boundary (c : arc) :
  is_arc c -> bd (path c.1 0 c.2) = delta (c.1 c.2) - delta (c.1 0).
Proof.
by move=> [_ hL _ _]; exact: (@indecomposable_path_boundary R h2 n _ 1).
Qed.

(** Source for [indecomposable_arc_boundary_mass_bound]:
    M(d f#[0, L]) <= 2 for an open arc and = 0 for an arc with
    f(L) = f(0), Federer 4.2.25, p. 421. *)
Lemma indecomposable_arc_boundary_mass_bound (c : arc) :
  is_arc c -> (M 0%N (bd (path c.1 0 c.2)) <= (2 * (open_arc c)%:R)%:E)%E.
Proof.
move=> hc; rewrite (indecomposable_arc_boundary hc).
rewrite /indecomposable_arc_open.
case: eqP=> [->|_] /=; last first.
  by rewrite mulr1; exact: indecomposable_dirac_difference_mass.
by rewrite subrr mulr0 (@current_mass_zero R h2 n 0%N Full hFull).
Qed.

(** Source for [indecomposable_sum_le_arcs]: termwise comparison of
    sums over a sequence of arcs, for the sums of 4.2.25, p. 421. *)
Lemma indecomposable_sum_le_arcs (F G : arc -> \bar R) (s : seq arc) :
  arcs s -> (forall c, is_arc c -> (F c <= G c)%E) ->
  (\sum_(c <- s) F c <= \sum_(c <- s) G c)%E.
Proof.
elim: s=> [|c s ih] hs h; first by rewrite !big_nil.
case: hs=> hc hs; rewrite !big_cons.
exact: leeD (h c hc) (ih hs h).
Qed.

(** Source for [indecomposable_arc_boundary_mass]: for a separated
    sequence s of arcs, sum_(c in s) M(d c#) <= M(d sum_(c in s) c#),
    Federer 4.2.25, p. 421, by the test function of 4.1.12, p. 368,
    equal to 1 at the end points and to -1 at the initial points of
    the open members. *)
Lemma indecomposable_arc_boundary_mass (s : seq arc) :
  arcs s -> separated s ->
  (\sum_(c <- s) M 0%N (bd (path c.1 0 c.2)) <=
    M 0%N (bd (\sum_(c <- s) path c.1 0 c.2)%R))%E.
Proof.
move=> hA hS.
pose Es : set XT := [set` ends s].
pose Ss : set XT := [set` starts s].
have hEc : compact Es by apply: finite_compact; exact: finite_seq.
have hSc : compact Ss by apply: finite_compact; exact: finite_seq.
have hEo : open (~` Ss) :=
  closed_openC (compact_closed (@metric_hausdorff R XT) hSc).
have hSo : open (~` Es) :=
  closed_openC (compact_closed (@metric_hausdorff R XT) hEc).
pose KE := @Build_smooth_compact_set R X NX hNX Full Es
  (fun _ _ => Logic.I) hEc.
pose KS := @Build_smooth_compact_set R X NX hNX Full Ss
  (fun _ _ => Logic.I) hSc.
have [gE [hgE1 [hgE2 hgE3]]] :=
  @current_bounded_neighbourhood_test_exists R h2 n KE (~` Ss) hEo
    (fun x hx hx' => indecomposable_ends_starts hS hx hx').
have [gS [hgS1 [hgS2 hgS3]]] :=
  @current_bounded_neighbourhood_test_exists R h2 n KS (~` Es) hSo
    (fun x hx hx' => indecomposable_ends_starts hS hx' hx).
pose phi := gE - gS.
have hEv x : x \in ends s -> coef phi x = 1.
  move=> hx; rewrite indecomposable_test_difference.
  rewrite (hgE3 x hx) zero_formK indecomposable_test_outside ?subr0 //.
  by move=> /hgS1; apply.
have hSv x : x \in starts s -> coef phi x = -1.
  move=> hx; rewrite indecomposable_test_difference.
  rewrite (hgS3 x hx) zero_formK indecomposable_test_outside ?sub0r //.
  by move=> /hgE1; apply.
have hTerm (s1 : seq arc) (c : arc) (s2 : seq arc) :
    s = s1 ++ c :: s2 -> is_arc c ->
    action (bd (path c.1 0 c.2)) phi = 2 * (open_arc c)%:R.
  move=> e hc; rewrite (indecomposable_arc_boundary hc).
  rewrite indecomposable_action_difference !dirac_current_evaluation.
  case ho: (open_arc c).
    have [h1 h0] := indecomposable_points_member s1 s2 ho.
    by rewrite -e in h1 h0; rewrite (hEv _ h1) (hSv _ h0) opprK mulr1.
  move: ho; rewrite /indecomposable_arc_open=> /negbFE /eqP ->.
  by rewrite subrr mulr0.
have hSum (t s1 : seq arc) : s = s1 ++ t ->
    \sum_(c <- t) action (bd (path c.1 0 c.2)) phi =
    \sum_(c <- t) 2 * (open_arc c)%:R.
  elim: t s1=> [|c t ih] s1 e; first by rewrite !big_nil.
  have hc : is_arc c.
    by move: hA; rewrite e=> /indecomposable_arcs_cat [_ [hc _]].
  rewrite !big_cons (hTerm s1 c t e hc).
  by rewrite (ih (rcons s1 c)) // cat_rcons.
have hValue : action (bd (\sum_(c <- s) path c.1 0 c.2)) phi =
    \sum_(c <- s) 2 * (open_arc c)%:R.
  by rewrite indecomposable_boundary_sum indecomposable_action_sum
    (hSum s [::]).
have hPhi : (@CurrentGlobalComass.value R h2 n 0%N Full (ev phi) <= 1)%E.
  apply: (@current_global_comass_bound R h2 n 0%N Full (ev phi) 1).2.
  move=> x _; rewrite current_zero_form_coefficient_norm.
  change (`|coef phi x| <= 1).
  rewrite indecomposable_test_difference.
  have /andP [a0 a1] := hgE2 x; have /andP [b0 b1] := hgS2 x.
  change (is_true (0 <= coef gE x)) in a0.
  change (is_true (coef gE x <= 1)) in a1.
  change (is_true (0 <= coef gS x)) in b0.
  change (is_true (coef gS x <= 1)) in b1.
  by rewrite ler_norml; apply/andP; split; lra.
have hUpper := @current_mass_unit_test_upper R h2 n 0%N Full hFull
  (bd (\sum_(c <- s) path c.1 0 c.2)) phi hPhi.
rewrite hValue -sumEFin in hUpper.
apply: le_trans hUpper.
exact: indecomposable_sum_le_arcs hA
  (fun c hc => indecomposable_arc_boundary_mass_bound hc).
Qed.

(** Source for [indecomposable_arc_normal_mass]: for a separated
    representation s of T, sum_(c in s) N(c#) <= N(T), Federer
    4.2.25, p. 421, from M(f#[0, L]) <= L (4.1.14, p. 371),
    M(T) = sum_c L_c and [indecomposable_arc_boundary_mass]. *)
Lemma indecomposable_arc_normal_mass (T : C 1%N) (s : seq arc) :
  indecomposable_arc_family T s -> separated s ->
  (\sum_(c <- s) N1 (path c.1 0 c.2) <= N1 T)%E.
Proof.
move=> [hA hT hM] hS.
have h1 : (\sum_(c <- s) M 1%N (path c.1 0 c.2) <= M 1%N T)%E.
  rewrite hM -sumEFin.
  apply: (@indecomposable_sum_le_arcs (fun c => M 1%N (path c.1 0 c.2))
    (fun c => (c.2)%:E) s hA)=> c [h0 hL _ _].
  have := @indecomposable_path_mass R h2 n _ 1 0 c.2 hL.
  by rewrite subr0 mul1r ger0_norm.
have h3 := indecomposable_arc_boundary_mass hA hS.
rewrite -hT in h3.
have := leeD h1 h3.
by rewrite -big_split.
Qed.

(** Source for [indecomposable_polyhedral_separated_family]: every
    T in P_1(R^n) has a separated representation s by arcs, with
    sum_(c in s) N(c#) <= N(T), Federer 4.2.25, p. 421 ("in the
    special case when T in P_1(R^n) by a simple combinatorial
    argument"), from 4.1.32, p. 393. *)
Lemma indecomposable_polyhedral_separated_family (T : C 1%N) :
  @is_integral_polyhedral_current R h2 n 1%N Full hFull T ->
  exists s, [/\ indecomposable_arc_family T s, separated s &
    (\sum_(c <- s) N1 (path c.1 0 c.2) <= N1 T)%E].
Proof.
move=> hT.
have [s0 hs0] := @indecomposable_polyhedral_arc_family R h2 n T hT.
have [s [hs hsep]] := @indecomposable_arc_family_minimal R h2 n T s0 hs0.
exists s; split=> //.
exact: indecomposable_arc_normal_mass.
Qed.
End IndecomposableCurveBoundaryTest.
