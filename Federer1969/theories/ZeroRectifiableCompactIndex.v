(** Federer (1969), 4.1.29, p. 386. In degree zero the
    fixed-index assertion holds for every compact K in U. By 4.1.24,
    p. 381, the rectifiable zero-currents are precisely the integral
    polyhedral zero-currents. Each generator is a Dirac current.
    Separate the points in K from the others. If K contains the support
    of the whole current, the second sum has empty support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import TopologicalGroupUP RealNormUP NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentDirac DiracCurrentBounds
  CurrentSupportGeometry CurrentSupportLinearUnion CurrentSupportExtensionality
  CurrentGermLocalGroup GeneratedAdditiveSubgroupUP PolyhedralCurrentGenerators
  PolyhedralCurrentAlgebra PolyhedralCurrentFiniteSums PolyhedralCurrentUnion
  PolyhedralNormal IntegralPolyhedralZeroLipschitzImage
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP RectifiableZeroPolyhedral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ZeroRectifiableCompactIndex.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x ->
  norm_domain_interior (inner_norm (@euclidean_inner_productP R n)) U x.
Variable K : smooth_compact_set hNX U.
Local Notation A := (smooth_compact_carrier K).
Local Notation C := (@current_space R h2 n U hU 0%N).
Local Notation support := (@current_support R h2 n U hU 0%N).
Local Notation point := (@dirac_current R h2 n U hU).
Local Notation Poly := (@integral_polyhedral_current_class R h2 n 0%N U hU K).
Local Notation ZPoint := (int * {x : X | A x})%type.

(** Source for [compact_integer_point_sum]: the integer multiples of the
    point generators of 4.1.22, p. 379, and 4.1.24, p. 381, with their
    centres in the particular compact K of 4.1.29, p. 386. *)
Definition compact_integer_point_sum (s : seq ZPoint) : C :=
  \sum_(p <- s) p.1%:~R *: point (proj1_sig p.2).

(** Source for [compact_integer_point_sum_polyhedral]: each such finite
    sum belongs to the fixed-K subgroup of 4.1.22, p. 379, as used in
    degree zero in 4.1.29, p. 386. *)
Lemma compact_integer_point_sum_polyhedral s : Poly (compact_integer_point_sum s).
Proof.
elim: s => [|p s hs].
- rewrite /compact_integer_point_sum big_nil.
  exact: integral_polyhedral_current_zero.
- rewrite /compact_integer_point_sum big_cons.
  apply: integral_polyhedral_current_add; last exact: hs.
  apply: integral_polyhedral_current_integer_multiple.
  exact: (@integral_polyhedral_dirac_in_index R h2 n U hU K
    (proj1_sig p.2) (proj2_sig p.2)).
Qed.

(** Source for [integral_polyhedral_zero_split_at_compact]: split each
    point generator according to its membership in K. The resulting
    finite sum agrees with the original current near every point of K,
    by the support law of 4.1.1, p. 344, as used in 4.1.29, p. 386. *)
Lemma integral_polyhedral_zero_split_at_compact (T : C) :
  @is_integral_polyhedral_current R h2 n 0%N U hU T ->
  exists s : seq ZPoint, support (T - compact_integer_point_sum s) `<=` ~` A.
Proof.
move=> [J hT].
pose G : set C := [set Q | exists s : seq ZPoint,
  support (Q - compact_integer_point_sum s) `<=` ~` A].
have hZero := @current_zero_has_empty_support R h2 n 0%N U hU.
have hG : is_subgroup (fun S Q : C => S + Q) (fun S => - S) 0 G.
  constructor.
  - exists [::]; rewrite /compact_integer_point_sum big_nil subr0.
    by move=> x hx; case: (hZero x hx).
  - move=> S Q [s hs] [t ht]; exists (s ++ t).
    have hCat : compact_integer_point_sum (s ++ t) =
        compact_integer_point_sum s + compact_integer_point_sum t.
      by rewrite /compact_integer_point_sum big_cat.
    have hEq : S + Q - compact_integer_point_sum (s ++ t) =
        (S - compact_integer_point_sum s) + (Q - compact_integer_point_sum t).
      by rewrite hCat opprD addrACA.
    have hUnion := @current_support_linear_union R h2 n 0%N U hU 1
      (S - compact_integer_point_sum s) (Q - compact_integer_point_sum t).
    rewrite scale1r in hUnion.
    rewrite hEq => x hx; case: (hUnion x hx) => h.
    + exact: hs x h.
    + exact: ht x h.
  - move=> S [s hs].
    pose t := [seq (- p.1, p.2) | p <- s].
    have hNeg : compact_integer_point_sum t = - compact_integer_point_sum s.
      rewrite /compact_integer_point_sum /t big_map -sumrN.
      by apply: eq_bigr => p _; rewrite /= mulrNz scaleNr.
    exists t.
    have hEq : - S - compact_integer_point_sum t = - (S - compact_integer_point_sum s).
      by rewrite hNeg opprB opprK addrC.
    have hUnion := @current_support_linear_union R h2 n 0%N U hU (-1)
      (S - compact_integer_point_sum s) 0.
    rewrite scaleN1r addr0 in hUnion.
    rewrite hEq => x hx; case: (hUnion x hx) => h.
    + exact: hs x h.
    + by case: (hZero x h).
have hGenerators : @polyhedral_simplex_generators R h2 n 0%N U hU J `<=` G.
  move=> S [v [hHull <-]]; rewrite open_oriented_simplex_point.
  pose c := v ord0.
  have hcU : U c := (@polyhedral_simplex_vertices_in_index R n 0%N U J v hHull ord0).2.
  case: (pselect (A c)) => hc.
  - exists [:: (1%Z, exist A c hc)].
    rewrite /compact_integer_point_sum big_seq1 /= scale1r subrr.
    by move=> x hx; case: (hZero x hx).
  - exists [::]; rewrite /compact_integer_point_sum big_nil subr0.
    move=> x hx.
    have hxc : x = c := @dirac_current_support_subset R h2 n U hU c hcU x hx.
    by rewrite hxc.
have hLeast : @integral_polyhedral_current_class R h2 n 0%N U hU J `<=` G :=
  generated_additive_subgroup_least
    (@integral_polyhedral_current_class_laws R h2 n 0%N U hU J) hG hGenerators.
exact: (@hLeast T hT).
Qed.

(** Source for [integral_polyhedral_zero_point_sum_in_support_index]:
    a compact K containing the support contains all centres needed in
    a finite signed point representation. This gives the degree-zero
    case of the fixed-index assertion in 4.1.29, p. 386. *)
Theorem integral_polyhedral_zero_point_sum_in_support_index (T : C) :
  @is_integral_polyhedral_current R h2 n 0%N U hU T ->
  support T `<=` A -> exists s : seq ZPoint, T = compact_integer_point_sum s.
Proof.
move=> hT hTK.
have [s hs] := integral_polyhedral_zero_split_at_compact hT.
pose P := compact_integer_point_sum s.
have hPK : support P `<=` A := (@integral_polyhedral_current_normal_support
  R h2 n 0%N U hU K P (compact_integer_point_sum_polyhedral s)).2.
have hDiff : T - P = (-1 : R) *: P + T by rewrite scaleN1r addrC.
have hIn : support (T - P) `<=` A.
  rewrite hDiff; exact: current_support_linear_subset hPK hTK.
have hEmpty : support (T - P) `<=` set0.
  move=> x hx; exact: False_rect _ (hs x hx (hIn x hx)).
have hEq := (@current_empty_support_iff_zero R h2 n 0%N U hU (T - P)).1 hEmpty.
exists s; by move/eqP: hEq; rewrite subr_eq0 => /eqP.
Qed.

(** Source for [rectifiable_zero_compact_index_iff]: the equality
    R_(0,K)(U) = R_0(U) intersect {T : spt T is contained in K},
    4.1.29, p. 386. In degree zero K can be any compact subset of U. *)
Theorem rectifiable_zero_compact_index_iff (T : C) :
  @is_rectifiable_current_supported_in R h2 n 0%N U hU K T <->
  @is_rectifiable_current R h2 n U hU 0%N T /\ support T `<=` A.
Proof.
split.
- move=> hT; split; first by exists K.
  exact: (@rectifiable_current_support R h2 n 0%N U hU K T hT).
- move=> [hT hSupp].
  have hPoly := (@rectifiable_zero_polyhedral_union_iff R h2 n U hU T).1 hT.
  have [s ->] := integral_polyhedral_zero_point_sum_in_support_index hPoly hSupp.
  apply: (@rectifiable_zero_polyhedral_iff R h2 n U hU K _).2.
  exact: compact_integer_point_sum_polyhedral.
Qed.
End ZeroRectifiableCompactIndex.
