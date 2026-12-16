(** Menne (2012), Lemma 5.7, pp. 27–28, parts (1)–(7). The file contains
    the objects of the lemma and its statement [menne2012_5_7_statement].
    The proof is given in other files.

    Lemma 5.7 reads: suppose n, Q ∈ P, 0 < L < ∞, 1 ≤ M < ∞ and
    0 < δ_i ≤ 1 for i ∈ {1, …, 5}. Then there exists a positive, finite
    number ε with the following property. If m ∈ P, m < n, 0 < r < ∞,
    0 < h ≤ ∞, h > 2δ_4 r, T = im p^*,
    U = {z : dist(z, C(T, 0, r, h)) < 2r}, V ∈ IV_m(U), ‖δV‖ is a Radon
    measure,
      (Q − 1 + δ_1) α(m) r^m ≤ ‖V‖(C(T, 0, r, h)) ≤ (Q + 1 − δ_2) α(m) r^m,
      ‖V‖(C(T, 0, r, h + δ_4 r) ∖ C(T, 0, r, h − 2δ_4 r)) ≤ (1 − δ_3) α(m) r^m,
      ‖V‖(U) ≤ M α(m) r^m,
    0 < δ ≤ ε, B is the set of z ∈ C(T, 0, r, h) with Θ^{*m}(‖V‖, z) > 0
    and a bad ball B(z, ρ), 0 < ρ < 2r, for δ, A = C(T, 0, r, h) ∖ B,
    A(x) = A ∩ {z : p(z) = x}, X_1 (X_2) is the set of x ∈ R^m ∩ B(0, r)
    with Σ_{z ∈ A(x)} Θ^m(‖V‖, z) = Q (≤ Q − 1) and Θ^m(‖V‖, z) ∈ P ∪ {0}
    for z ∈ A(x), N = R^m ∩ B(0, r) ∖ (X_1 ∪ X_2), and f : X_1 → Q_Q(R^{n−m})
    is characterised by Θ^m(‖V‖, z) = Θ^0(‖f(x)‖, q(z)) for x ∈ X_1 and
    z ∈ A(x), then the statements (1)–(7) displayed in
    [menne2012_5_7_conclusion] hold. Parts (8) and (9) are not stated here.

    Representation. As in Menne (2010), MultilayerStatements.v and
    ApproximationStatement.v, whose notation is reused. The ambient space
    R^n is R^{m+k} with k = n − m ∈ P; the hypothesis m < n becomes
    m + k = n. V is a varifold in U in the sense of
    [is_local_integral_varifold]; ‖V‖ is [local_varifold_weight]; ‖δV‖ is
    [allard_local_total_first_variation], a Radon measure on U by
    [menne_locally_bounded_variation]; the tilt integral
    ∫_{B(z, ρ) × G(n, m)} |S_♮ − T_♮| dV(ξ, S) is [menne_local_tilt]. The
    set U is ⋃_{c ∈ C(T, 0, r, h)} U(c, 2r) ([menne_ball_union]), and B is
    [menne_3_15_bad_set], whose text coincides with that of 5.7. The height
    h is an extended real. Densities Θ^m(‖V‖, ·) are the partial function
    [metric_density]; Θ^{*m} is [upper_metric_density]. The assertion
    Θ^m(‖V‖, z) ∈ P ∪ {0} includes the existence of the density, so the sum
    over A(x) is written with the upper density. Sums over sets are
    Federer's [nonnegative_sum]. L^m is [euclidean_lebesgue_measure];
    α(m) is [euclidean_unit_ball_volume]; universal measurability is
    [menne_universally_measurable] of 5.1. Q_Q(R^k) is
    [menne_multiple_point_space] with the matching metric G; f is a total
    map of which only the values on X_1 matter, Θ^0(‖f(x)‖, y) is
    [menne_multiplicity], and Lip f ≤ L is the Lipschitz inequality with
    constant L on X_1. The point (x, y) ∈ R^m × R^{n−m} is the point z of
    R^n with p(z) = x and q(z) = y. The sets B_{a,ρ}, C_{a,ρ} and D_{a,ρ} of
    (6) are Codex's [menne_local_bad_set], [menne_base_defect_set] and
    [menne_cylinder_defect_set]. In (5), the notation of Menne (2010),
    3.15(7)(a)(b) is used: ap A f(x) is represented by its sheets
    ([menne_affine_multiple_point]), Tan^m(‖V‖, z) is Allard's
    [approximate_tangent_plane] and Tan is Federer's [norm_tangent_cone].

    Divergences.
    (a) Menne fixes p and q as the coordinate projections of
        R^n = R^m × R^{n−m} (2.6). The statement is made for every pair of
        orthogonal projections p, q with T = im p^* and p ∘ q^* = 0
        ([menne_3_14_projections]), as MK2, Lemma 8.2, uses it. Menne's
        case is an instance; the general case follows from it by an
        orthogonal change of coordinates.
    (b) Part (2) is stated for A ∩ spt ‖V‖ ∩ {z : Θ^{*m}(‖V‖, z) > 0} in
        place of A ∩ spt ‖V‖. The printed inclusion fails at points of
        A ∩ spt ‖V‖ with Θ^{*m}(‖V‖, z) = 0; see the example in the header
        of Menne (2010), ApproximationStatement.v, which applies verbatim
        to 5.7(2) and to Menne (2012), 3.14(2).
    (c) Parts (8) and (9) are omitted. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerMetric InnerNorm Hom HomInner AdjointUP OrthogonalMaps MetricClosedBalls
  CoveringFamilyUP MetricDensities PartialFunctionUP PartialFunctionBasic MeasureUP
  MeasureAlmostUP MeasureSupport NonnegativeSum EuclideanBallVolume ExtendedPositivePower
  MetricSubsetBackground TopologicalBorel EuclideanLebesgueDimensions TangentConeUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints
  MultilayerStatements ApproximationStatement.
From Menne2012 Require Import UniversalMeasurability BadFibreRegions.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximationObjects.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (m + k))).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Xk := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation Ball := (@metric_closed_ball R _).
Variables (mu : set X -> \bar R) (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).

(** Source for [menne2012_fibre]: Menne (2012), 3.14 and 5.7, p. 28:
    A(x) = A ∩ {z : p(z) = x} for x ∈ R^m. Definition. *)
Definition menne2012_fibre (A : set X) (x : Xm) : set X := [set z | A z /\ p z = x].

(** Source for [menne2012_natural_density]: Menne (2012), 3.14 and 5.7,
    p. 28: Θ^m(‖V‖, z) ∈ P ∪ {0}, including the existence of the density.
    Definition. *)
Definition menne2012_natural_density (z : X) : Prop :=
  exists j : nat, partial_function_graph (metric_density m mu) z (j%:R)%:E.

(** Source for [menne2012_X1]: Menne (2012), 3.14 and 5.7, p. 28: X_1 is
    the set of all x ∈ R^m ∩ B(0, r) such that
    Σ_{z ∈ A(x)} Θ^m(‖V‖, z) = Q and Θ^m(‖V‖, z) ∈ P ∪ {0} for z ∈ A(x).
    Definition. *)
Definition menne2012_X1 (A : set X) (r : R) (Q : nat) : set Xm :=
  [set x | Ball (0 : Xm) r x /\
    nonnegative_sum (menne2012_fibre A x) (upper_metric_density m mu) = (Q%:R)%:E /\
    forall z, menne2012_fibre A x z -> menne2012_natural_density z].

(** Source for [menne2012_X2]: Menne (2012), 3.14 and 5.7, p. 28: X_2 is
    the set of all x ∈ R^m ∩ B(0, r) such that
    Σ_{z ∈ A(x)} Θ^m(‖V‖, z) ≤ Q − 1 and Θ^m(‖V‖, z) ∈ P ∪ {0} for
    z ∈ A(x). Definition. *)
Definition menne2012_X2 (A : set X) (r : R) (Q : nat) : set Xm :=
  [set x | Ball (0 : Xm) r x /\
    (nonnegative_sum (menne2012_fibre A x) (upper_metric_density m mu) <=
      (Q%:R - 1)%:E)%E /\
    forall z, menne2012_fibre A x z -> menne2012_natural_density z].

(** Source for [menne2012_N]: Menne (2012), 3.14 and 5.7, p. 28:
    N = R^m ∩ B(0, r) ∖ (X_1 ∪ X_2). Definition. *)
Definition menne2012_N (A : set X) (r : R) (Q : nat) : set Xm :=
  Ball (0 : Xm) r `\` (menne2012_X1 A r Q `|` menne2012_X2 A r Q).

(** Source for [menne2012_f_requirement]: Menne (2012), 3.14 and 5.7,
    p. 28: f : X_1 → Q_Q(R^{n−m}) is characterised by the requirement
    Θ^m(‖V‖, z) = Θ^0(‖f(x)‖, q(z)) whenever x ∈ X_1 and z ∈ A(x).
    Definition. *)
Definition menne2012_f_requirement (A : set X) (r : R) (Q : nat)
    (f : R_n R m -> menne_multiple_point_space Xk Q) : Prop :=
  forall (x : Xm) z, menne2012_X1 A r Q x -> menne2012_fibre A x z ->
    partial_function_graph (metric_density m mu) z
      ((menne_multiplicity (f x) (q z : Xk))%:R)%:E.

(** Source for [menne2012_graph_in_cylinder]: Menne (2012), 5.7(7),
    p. 28: graph_Q f|B(p(a), ρ) ⊂ C(T, a, ρ, δ_4 ρ/2), with (x, y) the point
    z of R^n with p(z) = x and q(z) = y. Definition. *)
Definition menne2012_graph_in_cylinder (Q : nat) (X1 : set Xm)
    (f : R_n R m -> menne_multiple_point_space Xk Q) (base : set Xm) (C : set X) : Prop :=
  forall (x : Xm) (y : Xk), X1 x -> base x -> menne_qpoint_support (f x) y ->
    forall z : X, p z = x -> q z = y -> C z.

(** Source for [menne2012_height_bound]: Menne (2012), 3.14(2) and
    5.7(2), p. 28: q[A ∩ spt ‖V‖] ⊂ B(0, h − δ_4 r), here for the points of
    A ∩ spt ‖V‖ with Θ^{*m}(‖V‖, z) > 0 (correction (b) of the header);
    s stands for δ_4 r. Definition. *)
Definition menne2012_height_bound (A : set X) (h : \bar R) (s : R) : Prop :=
  forall z, A z -> measure_support mu z -> (0 < upper_metric_density m mu z)%E ->
    ((inner_norm (@euclidean_inner_productP R k) (q z))%:E <= h - s%:E)%E.

(** Source for [menne2012_lipschitz_bound]: Menne (2012), 3.14(3) and
    5.7(4), p. 28: f is Lipschitzian with Lip f ≤ L, that is L is a
    Lipschitz constant of f on X_1. Definition. *)
Definition menne2012_lipschitz_bound (Q : nat) (X1 : set Xm)
    (f : R_n R m -> menne_multiple_point_space Xk Q) (L : R) : Prop :=
  forall x y, X1 x -> X1 y -> mdist (f x) (f y) <= L * mdist x y.

(** Source for [menne2012_tangent_property]: Menne (2012), 3.14(4) and
    5.7(5), p. 28: for L^m almost all x ∈ X_1, (a) f is approximately
    strongly affinely approximable at x, and (b) if (x, y) ∈ graph_Q f then
    Tan^m(‖V‖, (x, y)) = Tan(graph_Q ap A f(x), (x, y)) ∈ G(n, m). The
    representation is that of Menne (2010), 3.15(7)(a)(b), in
    ApproximationStatement.v. Definition. *)
Definition menne2012_tangent_property (Q : nat) (X1 : set Xm)
    (f : R_n R m -> menne_multiple_point_space Xk Q) : Prop :=
  measure_almost_everywhere_on (@euclidean_lebesgue_measure R m) X1 [set x |
    exists (values : 'I_Q -> R_n R k) (linear : 'I_Q -> Hom (R_n R m) (R_n R k)),
      let g := menne_affine_multiple_point values linear in
      (menne_approximate_affine_model X1 f x g /\
        (forall (values' : 'I_Q -> R_n R k) (linear' : 'I_Q -> Hom (R_n R m) (R_n R k)),
          (forall v, menne_affine_multiple_point values' linear' v = g v) ->
          menne_equal_base_linear_parts values' linear')) /\
      forall z : X, p z = x -> menne_qpoint_support (f x) (q z) ->
        exists S : projection_grassmann R (m + k) m,
          partial_function_graph (@approximate_tangent_plane R (m + k) m mu) z S /\
          [set (p v, q v) | v in range (set_val S : Hom E E)] =
            norm_tangent_cone (@menne_join_norm R m k)
              (menne_qvalued_graph setT (fun w => g (w - x))) (x, q z)].

End ApproximationObjects.

Section Lemma57Statement.
Variable R : realType.
Local Notation E m k := (R_n R (m + k)).
Local Notation X m k := (inner_metric_space (@euclidean_inner_productP R (m + k))).
Local Notation Xm m := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation G m k := (projection_grassmann R (m + k) m).
Local Notation Loc m k W :=
  (@metric_subset R (grassmann_bundle R (m + k) m)
    (@grassmann_bundle_point R (m + k) m @^-1` W)).
Local Notation Nk k := (inner_norm (@euclidean_inner_productP R k)).
Local Notation omega m := (euclidean_unit_ball_volume R m).
Local Notation QQ k Q := (menne_multiple_point_space
  (inner_metric_space (@euclidean_inner_productP R k)) Q).

(** Source for [menne2012_gamma7]: Menne (2012), 5.7(7), p. 28:
    Γ_(7) = 3 + 2Q + (12Q + 6) 5^m. Definition. *)
Definition menne2012_gamma7 (m Q : nat) : R :=
  3 + 2 * Q%:R + (12 * Q%:R + 6) * 5 ^+ m.

(** Source for [menne2012_5_7_hypotheses]: Menne (2012), Lemma 5.7,
    pp. 27–28: the hypotheses on m, r, h, T, p, q, V and δ, with U and B
    as in the lemma, for given n, Q, M, δ_1, …, δ_4 and ε. Definition. *)
Definition menne2012_5_7_hypotheses (n Q m k : nat) (M delta1 delta2 delta3 delta4 epsilon : R)
    (r : R) (h : \bar R) (T : G m k) (p : Hom (E m k) (R_n R m)) (q : Hom (E m k) (R_n R k))
    (V : set (Loc m k (menne_ball_union (menne_cylinder T 0 r h) (2 * r))) -> \bar R)
    (delta : R) : Prop :=
  let C := menne_cylinder T 0 r h in
  let U := menne_ball_union C (2 * r) in
  let mu := local_varifold_weight V in
  [/\ [/\ (0 < m)%N, (0 < k)%N, (m + k)%N = n, 0 < r & (0 < h)%E],
    ((2 * delta4 * r)%:E < h)%E /\ menne_3_14_projections T p q,
    is_local_integral_varifold V /\ menne_locally_bounded_variation V,
    [/\ (((Q%:R - 1 + delta1) * omega m * r ^+ m)%:E <= mu C)%E,
      (mu C <= ((Q%:R + 1 - delta2) * omega m * r ^+ m)%:E)%E,
      (mu (menne_cylinder T 0%R r (h + (delta4 * r)%:E)%E `\`
          menne_cylinder T 0%R r (h - (2 * delta4 * r)%:E)%E) <=
        ((1 - delta3) * omega m * r ^+ m)%:E)%E &
      (mu U <= (M * omega m * r ^+ m)%:E)%E] &
    0 < delta <= epsilon].

(** Source for [menne2012_5_7_conclusion]: Menne (2012), Lemma 5.7(1)–(7),
    p. 28, for the data of [menne2012_5_7_hypotheses] and a map f with
    the requirement of the lemma; (2) with the correction (b) of the
    header. Definition of the conclusion. *)
Definition menne2012_5_7_conclusion (Q m k : nat) (L delta4 : R)
    (r : R) (h : \bar R) (T : G m k) (p : Hom (E m k) (R_n R m)) (q : Hom (E m k) (R_n R k))
    (V : set (Loc m k (menne_ball_union (menne_cylinder T 0 r h) (2 * r))) -> \bar R)
    (delta : R) (f : R_n R m -> QQ k Q) : Prop :=
  let C := menne_cylinder T 0 r h in
  let U := menne_ball_union C (2 * r) in
  let mu := local_varifold_weight V in
  let variation := @allard_local_total_first_variation R (m + k) m U V in
  let tilt := menne_local_tilt T V in
  let B := menne_3_15_bad_set mu variation tilt C r delta in
  let A := C `\` B in
  let X1 := menne2012_X1 mu p A r Q in
  let X2 := menne2012_X2 mu p A r Q in
  let Leb := @euclidean_lebesgue_measure R m in
  let pm := (fun z : X m k => (p z : Xm m)) in
  let density := metric_density m mu in
  (* (1) *)
  [/\ menne_universally_measurable R X1, menne_universally_measurable R X2 &
    Leb (menne2012_N mu p A r Q) = 0%E] /\
  (* (2) *)
  [/\ borel_set A, borel_set B & menne2012_height_bound mu q A h (delta4 * r)] /\
  (* (3) *)
  pm @` (A `&` [set z | partial_function_graph density z (Q%:R)%:E]) `<=` X1 /\
  (* (4) *)
  menne2012_lipschitz_bound X1 f L /\
  (* (5) *)
  menne2012_tangent_property mu p q X1 f /\
  (* (6) and (7) *)
  forall (a : X m k) (rho : R),
    let Ca := menne_cylinder T a rho (delta4 * rho)%:E in
    let base := metric_closed_ball (p a : Xm m) rho in
    let Baro := menne_local_bad_set B Ca in
    let Caro := menne_base_defect_set pm B Ca base X1 in
    let Daro := menne_cylinder_defect_set pm B Ca base X1 in
    C a -> 0 < rho -> rho <= r - inner_norm (@euclidean_inner_productP R m) (p a) ->
    ((Nk k (q a) + delta4 * rho)%:E <= h)%E ->
    (* (6) *)
    [/\ borel_set Baro, menne_universally_measurable R Caro &
      menne_universally_measurable R Daro] /\
    (* (7) *)
    (menne2012_graph_in_cylinder p q X1 f base (menne_cylinder T a rho (delta4 * rho / 2)%:E) ->
     (((Q%:R - 1 / 4) * omega m * rho ^+ m)%:E <= mu Ca)%E ->
     (Leb Caro + mu Daro <= (menne2012_gamma7 m Q)%:E * mu Baro)%E).

(** Source for [menne2012_5_7_statement]: Menne (2012), Lemma 5.7(1)–(7),
    pp. 27–28, with the representation and the divergences (a)–(c) of
    the header. Statement. *)
Definition menne2012_5_7_statement : Prop :=
  forall (n Q : nat) (L M delta1 delta2 delta3 delta4 delta5 : R),
    (0 < n)%N -> (0 < Q)%N -> 0 < L -> 1 <= M ->
    0 < delta1 <= 1 -> 0 < delta2 <= 1 -> 0 < delta3 <= 1 -> 0 < delta4 <= 1 ->
    0 < delta5 <= 1 ->
  exists epsilon : R, 0 < epsilon /\
  forall (m k : nat) (r : R) (h : \bar R) (T : G m k) (p : Hom (E m k) (R_n R m))
      (q : Hom (E m k) (R_n R k))
      (V : set (Loc m k (menne_ball_union (menne_cylinder T 0 r h) (2 * r))) -> \bar R)
      (delta : R) (f : R_n R m -> QQ k Q),
    menne2012_5_7_hypotheses n Q M delta1 delta2 delta3 delta4 epsilon p q V delta ->
    menne2012_f_requirement (local_varifold_weight V) p q
      (menne_cylinder T 0 r h `\` menne_3_15_bad_set (local_varifold_weight V)
        (@allard_local_total_first_variation R (m + k) m
          (menne_ball_union (menne_cylinder T 0 r h) (2 * r)) V)
        (menne_local_tilt T V) (menne_cylinder T 0 r h) r delta) r f ->
    menne2012_5_7_conclusion L delta4 p q V delta f.

End Lemma57Statement.
