(** MK2, Lemma 8.2, hypotheses (i)–(x) and (xii)–(xvi), pp. 33–35, in the
    representation of Menne (2012), Lemma 5.7 (Lemma57Statement.v), and the
    first step of the proof of the Lipschitz bound, p. 35: the restriction
    V' = V⌞(U_0 × G(n, m)) ∈ IV_m(U_0) has the same B, A, X and f as V.

    Representation. As in Lemma57Statement.v, the ambient space R^n is
    R^{m+k} with k = n − m ∈ P. The adapted projections of (ii) are given
    with their adjoints j = p^* and l = q^*: j and l are orthogonal
    injections, im j is the fixed set of T and im l is the kernel of T,
    that is T^⊥ ([mk2_8_2_projections]; compare [mk2_adapted_projections]
    of Section8GraphTangentAngle.v, written there for R^n and R^{n−m}). The
    set U_0 = C(T, 0, r, h) + U(0, 2r) is [menne_ball_union] of the
    cylinder, as in 5.7. V is a varifold in U in the sense of
    [is_local_integral_varifold]; ‖V‖ is [local_varifold_weight]; ‖δV‖ is
    [allard_local_total_first_variation]; its Radon property is its
    finiteness on compact subsets of U ([menne_locally_bounded_variation]),
    as in 5.7. B is [menne_3_15_bad_set] with γ, whose text coincides with
    (vii). In (ix), Θ^m(‖V‖, z) ∈ N includes the existence of the density;
    the sum over A(x) is written with the upper density, as in 5.7. Only
    the values of f on X matter. In (xiv) the density Θ^m(‖V‖, 0) is a
    number θ with 0 < θ < ∞ and the inequalities are multiplied out. The
    restriction V' is [allard_local_open_restrict] (Allard 3.1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerMetric InnerNorm HomInner AdjointUP AdjointLaws
  AdjointCriteria OrthogonalMaps MetricClosedBalls MetricDensities PartialFunctionUP
  CoveringFamilyUP PositiveRadiusEventualCongruence MeasureUP MeasureBasic MeasureSupport
  MeasurePushforward MeasureDensity NonnegativeSum
  EuclideanBallVolume ExtendedPositivePower MetricSubsetBackground
  EuclideanLebesgueDimensions.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardVarifolds
  AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement
  AllardLocalVarifoldOpenRestriction.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements
  ApproximationStatement.
From Menne2012 Require Import Lemma57Statement.
From MK2 Require Import HeightCylinderGeometry Section8TiltMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [mk2_upper_density_local_agreement]: Federer 2.10.19,
    p. 181: the upper densities of two measures at a point agree when the
    measures agree on the subsets of an open neighbourhood of the point.
    Supporting lemma. *)
Lemma mk2_upper_density_local_agreement (R : realType) (X : metricType R) (k : nat)
    (mu nu : set X -> \bar R) (U : set X) (x : X) :
  open U -> U x -> (forall A, A `<=` U -> mu A = nu A) ->
  upper_metric_density k mu x = upper_metric_density k nu x.
Proof.
move=> open_U in_U agree.
have [e e0 outside] := (metricType_numDomainType.nbhs_mdistP x U).1
  (open_nbhs_nbhs (conj open_U in_U)).
have ratios t : 0 < t < e -> metric_ball_density k mu x t = metric_ball_density k nu x t.
  move=> /andP [_ te].
  rewrite /metric_ball_density (agree (@metric_closed_ball R X x t)) //.
  by move=> y hy; exact: outside y (le_lt_trans hy te).
have [upper _] := @positive_radius_limits_eventual_congr R
  (metric_ball_density k mu x) (metric_ball_density k nu x) e e0 ratios.
by rewrite /upper_metric_density upper.
Qed.

Section LemmaSetting.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation Em := (R_n R m).
Local Notation Ek := (R_n R k).
Local Notation P := (@euclidean_inner_product R (m + k)).
Local Notation Pm := (@euclidean_inner_product R m).
Local Notation Pk := (@euclidean_inner_product R k).
Local Notation hP := (@euclidean_inner_productP R (m + k)).
Local Notation hPm := (@euclidean_inner_productP R m).
Local Notation hPk := (@euclidean_inner_productP R k).
Local Notation X := (inner_metric_space hP).
Local Notation Xm := (inner_metric_space hPm).
Local Notation Xk := (inner_metric_space hPk).
Local Notation N := (inner_norm hP).
Local Notation Nm := (inner_norm hPm).
Local Notation Nk := (inner_norm hPk).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation GB := (grassmann_bundle R (m + k) m).
Local Notation pi := (@grassmann_bundle_point R (m + k) m).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation QQ Q := (menne_multiple_point_space Xk Q).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation omega := (euclidean_unit_ball_volume R m).

(** Source for [mk2_8_2_projections]: MK2, Lemma 8.2(ii), p. 33:
    p ∈ O^*(n, m), im p^* = T, q ∈ O^*(n, n − m), im q^* = T^⊥, with
    j = p^* and l = q^*; T is identified with the orthogonal projection
    onto T. Definition. *)
Definition mk2_8_2_projections (T : G) (p : Hom E Em) (q : Hom E Ek) : Prop :=
  exists (j : Hom Em E) (l : Hom Ek E),
  [/\ is_orthogonal_map Pm P (hom_as_linear j) /\
      is_adjoint Pm P (hom_as_linear j) (hom_as_linear p),
    is_orthogonal_map Pk P (hom_as_linear l) /\
      is_adjoint Pk P (hom_as_linear l) (hom_as_linear q),
    (forall z, (set_val T : Hom E E) z = z <-> range j z) &
    (forall z, (set_val T : Hom E E) z = 0 <-> range l z)].

(** Source for [mk2_8_2_U0]: MK2, Lemma 8.2(iii), p. 33:
    U_0 = C(T, 0, r, h) + U(0, 2r). Definition. *)
Definition mk2_8_2_U0 (T : G) (r : R) (h : \bar R) : set X :=
  menne_ball_union (menne_cylinder T 0 r h) (2 * r).

(** Source for [mk2_8_2_X]: MK2, Lemma 8.2(ix), p. 34: X is the set of
    all x ∈ p[A] such that Σ_{z ∈ A(x)} Θ^m(‖V‖, z) = Q and
    Θ^m(‖V‖, z) ∈ N for z ∈ A(x). Definition. *)
Definition mk2_8_2_X (mu : set X -> \bar R) (p : Hom E Em) (A : set X) (Q : nat) : set Xm :=
  [set x | (exists2 z, A z & p z = x) /\
    nonnegative_sum (menne2012_fibre p A x) (upper_metric_density m mu) = (Q%:R)%:E /\
    forall z, menne2012_fibre p A x z -> menne2012_natural_density mu z].

(** Source for [mk2_8_2_f_requirement]: MK2, Lemma 8.2(x), p. 34:
    f : X → Q_Q(R^{n−m}) satisfies Θ^m(‖V‖, z) = Θ^0(‖f(x)‖, q(z))
    whenever x ∈ X and z ∈ A(x). Definition. *)
Definition mk2_8_2_f_requirement (mu : set X -> \bar R) (p : Hom E Em) (q : Hom E Ek)
    (A : set X) (Q : nat) (f : Em -> QQ Q) : Prop :=
  forall (x : Xm) z, mk2_8_2_X mu p A Q x -> menne2012_fibre p A x z ->
    partial_function_graph (metric_density m mu) z
      ((menne_multiplicity (f x) (q z : Xk))%:R)%:E.

(** Source for [mk2_8_2_data]: MK2, Lemma 8.2(i)–(vi), p. 33, except the
    condition γ ∈ (0, ε] of (i): 2 ≤ m < n, 0 < r < ∞, 0 < h ≤ ∞,
    h > 2δr; (ii); U_0, U open with U_0 ∪ U(0, 4r) ⊆ U, V ∈ IV_m(U), ‖δV‖
    a Radon measure; the mass conditions (iv)–(vi). Definition. *)
Definition mk2_8_2_data (Q : nat) (M delta r : R) (h : \bar R) (T : G) (p : Hom E Em)
    (q : Hom E Ek) (U : set X) (V : set (Loc U) -> \bar R) : Prop :=
  let C := menne_cylinder T 0 r h in
  let mu := local_varifold_weight V in
  [/\ [/\ (2 <= m)%N, (0 < k)%N, 0 < r, (0 < h)%E & ((2 * delta * r)%:E < h)%E],
    mk2_8_2_projections T p q,
    [/\ open U, mk2_8_2_U0 T r h `<=` U, metric_open_ball (0 : X) (4 * r) `<=` U,
      is_local_integral_varifold V & menne_locally_bounded_variation V],
    [/\ (((Q%:R - 1 + delta) * omega * r ^+ m)%:E <= mu C)%E,
      (mu C <= ((Q%:R + 1 - delta) * omega * r ^+ m)%:E)%E &
      (mu (menne_cylinder T 0%R r (h + (delta * r)%:E)%E `\`
          menne_cylinder T 0%R r (h - (2 * delta * r)%:E)%E) <=
        ((1 - delta) * omega * r ^+ m)%:E)%E] &
    (mu (mk2_8_2_U0 T r h) <= (M * omega * r ^+ m)%:E)%E].

(** Source for [mk2_8_2_centred]: MK2, Lemma 8.2(xii)–(xiv), p. 34:
    ‖δV‖(B(0, ρ)) < 4^{−m−1} γ ‖V‖(B(0, ρ))^{1−1/m},
    ∫_{B(0, ρ) × G(n, m)} |S − T| dV(ξ, S) < 4^{−m−1} γ ‖V‖(B(0, ρ)) and
    1 − 1/2 ≤ ‖V‖(B(0, ρ))/(α(m) ρ^m Θ^m(‖V‖, 0)) ≤ 1 + 1/2 for
    ρ ∈ (0, 4r). The quotient in (xiv) presupposes 0 < Θ^m(‖V‖, 0) < ∞;
    the density is written θ and the inequalities are multiplied out.
    Definition. *)
Definition mk2_8_2_centred (gamma r : R) (T : G) (U : set X) (V : set (Loc U) -> \bar R) :
    Prop :=
  let mu := local_varifold_weight V in
  let c := ((4 : R) ^+ m.+1)^-1 * gamma in
  [/\ forall rho, 0 < rho < 4 * r ->
      (@allard_local_total_first_variation R (m + k) m U V (Ball 0%R rho) <
        c%:E * extended_positive_power (mu (Ball 0%R rho)) (1 - m%:R^-1))%E,
    forall rho, 0 < rho < 4 * r ->
      (menne_local_tilt T V (Ball 0%R rho) < c%:E * mu (Ball 0%R rho))%E &
    exists theta : R, [/\ 0 < theta, partial_function_graph (metric_density m mu) 0 theta%:E &
      forall rho, 0 < rho < 4 * r ->
        (((1 - 1 / 2) * (omega * rho ^+ m * theta))%:E <= mu (Ball 0%R rho))%E /\
        (mu (Ball 0%R rho) <= ((1 + 1 / 2) * (omega * rho ^+ m * theta))%:E)%E]].

(** Source for [mk2_8_2_Xi]: MK2, Lemma 8.2(xv), p. 34:
    Ξ(s) = ‖δV‖(C(T, 0, 3s, 3s))^{m/(m−1)}
      + ∫_{C(T, 0, 3s, 3s) × G(n, m)} ‖S − T‖^2 dV(ξ, S),
    with the operator norm ‖·‖ ([mk2_squared_tilt]) and
    m/(m − 1) = (1 − 1/m)^{−1}. Definition. *)
Definition mk2_8_2_Xi (T : G) (U : set X) (V : set (Loc U) -> \bar R) (s : R) : \bar R :=
  let W := mk2_closed_cylinder T 0%R (3 * s) (3 * s) in
  (extended_positive_power (@allard_local_total_first_variation R (m + k) m U V W)
      (1 - m%:R^-1)^-1 +
    mk2_squared_tilt T (@allard_local_to_ambient R (m + k) m U V) W)%E.

(** Source for [mk2_8_2_height]: MK2, Lemma 8.2(xvi), p. 34:
    dist(z, T) ≤ |z|/2 for z ∈ spt ‖V‖, with dist(z, T) = |z − T(z)|.
    Definition. *)
Definition mk2_8_2_height (T : G) (U : set X) (V : set (Loc U) -> \bar R) : Prop :=
  forall z : X, measure_support (local_varifold_weight V) z ->
    N (z - (set_val T : Hom E E) z) <= N z / 2.

(** Source for [mk2_8_2_projections_menne]: MK2, Lemma 8.2(ii), and
    Menne (2010), 3.14, p. 389: the adapted projections of MK2 satisfy
    Menne's condition p ∘ q^* = 0. Supporting lemma. *)
Lemma mk2_8_2_projections_menne (T : G) p q :
  mk2_8_2_projections T p q -> menne_3_14_projections T p q.
Proof.
move=> [j [l [[hj hpj] [hl hql] image_j kernel_T]]].
have hT := projection_grassmannP T.
exists j, l; split=> // y.
apply: (@inner_vectors_ext R Em Pm hPm)=> x.
change (Pm x (hom_as_linear p (l y)) = Pm x 0).
rewrite hpj (bil0r (inner_bilinear hPm)).
have fixed : (set_val T : Hom E E) (j x) = j x by apply/image_j; exists x.
have zero : (set_val T : Hom E E) (l y) = 0 by apply/kernel_T; exists y.
change (P (j x) (l y) = 0).
by rewrite -fixed (orthogonal_projector_symmetric hT) zero (bil0r (inner_bilinear hP)).
Qed.

(** Source for [mk2_8_2_projections_norms]: MK2, Lemma 8.2(ii): with
    T = p^* ∘ p and T^⊥ = q^* ∘ q one has |T(z)| = |p(z)| and
    |z − T(z)| = |q(z)| for z ∈ R^n. Supporting lemma. *)
Lemma mk2_8_2_projections_norms (T : G) p q :
  mk2_8_2_projections T p q ->
  forall z : E, N ((set_val T : Hom E E) z) = Nm (p z) /\
    N (z - (set_val T : Hom E E) z) = Nk (q z).
Proof.
move=> [j [l [[hj hpj] [hl hql] image_j kernel_T]]] z.
have hT := projection_grassmannP T.
pose S := (set_val T : Hom E E).
have cancel_j : cancel j p := (orthogonal_iff_adjoint_left_inverse hPm hpj).1 hj.
have cancel_l : cancel l q := (orthogonal_iff_adjoint_left_inverse hPk hql).1 hl.
have [y _ hy] := (image_j (S z)).1 (orthogonal_projector_idempotent hT z).
have rest : S (z - S z) = 0.
  by rewrite (linB (hom_linear S)) (orthogonal_projector_idempotent hT) subrr.
have [v _ hv] := (kernel_T (z - S z)).1 rest.
have qj x : q (j x) = 0.
  apply: (@inner_vectors_ext R Ek Pk hPk)=> w.
  change (Pk w (hom_as_linear q (j x)) = Pk w 0).
  rewrite hql (bil0r (inner_bilinear hPk)).
  have fixed : S (j x) = j x by apply/image_j; exists x.
  have zero : S (l w) = 0 by apply/kernel_T; exists w.
  change (P (l w) (j x) = 0).
  by rewrite -fixed -(orthogonal_projector_symmetric hT) zero (bil0l (inner_bilinear hP)).
have pl w : p (l w) = 0.
  apply: (@inner_vectors_ext R Em Pm hPm)=> x.
  change (Pm x (hom_as_linear p (l w)) = Pm x 0).
  rewrite hpj (bil0r (inner_bilinear hPm)).
  have fixed : S (j x) = j x by apply/image_j; exists x.
  have zero : S (l w) = 0 by apply/kernel_T; exists w.
  change (P (j x) (l w) = 0).
  by rewrite -fixed (orthogonal_projector_symmetric hT) zero (bil0r (inner_bilinear hP)).
have split_z : z = j y + l v by rewrite hy hv addrC subrK.
have pz : p z = y by rewrite split_z (linD (hom_linear p)) pl addr0 cancel_j.
have qz : q z = v by rewrite split_z (linD (hom_linear q)) qj add0r cancel_l.
split.
- by rewrite -hy pz (orthogonal_map_norm hPm hP hj).
- by rewrite -hv qz (orthogonal_map_norm hPk hP hl).
Qed.

(** Source for [mk2_8_2_U0_open]: MK2, Lemma 8.2(iii), p. 33: U_0 is
    open, as a union of open balls. Supporting lemma. *)
Lemma mk2_8_2_U0_open (T : G) (r : R) (h : \bar R) : open (mk2_8_2_U0 T r h).
Proof. by apply: bigcup_open=> z _; exact: metric_open_ball_open. Qed.

(** Source for [mk2_8_2_ball_U0]: MK2, proof of the Lipschitz bound,
    p. 35: if z ∈ C(T, 0, r, h) and 0 < ρ < 2r, then B(z, ρ) ⊆ U_0.
    Supporting lemma. *)
Lemma mk2_8_2_ball_U0 (T : G) (r : R) (h : \bar R) (z : X) (rho : R) :
  menne_cylinder T 0 r h z -> rho < 2 * r -> Ball z rho `<=` mk2_8_2_U0 T r h.
Proof. by move=> hz hrho y hy; exists z=> //; exact: le_lt_trans hy hrho. Qed.

(** Source for [mk2_8_2_cylinder_U0]: MK2, Lemma 8.2(iii), p. 33:
    C(T, 0, r, h) ⊆ U_0. Supporting lemma. *)
Lemma mk2_8_2_cylinder_U0 (T : G) (r : R) (h : \bar R) :
  0 < r -> menne_cylinder T 0 r h `<=` mk2_8_2_U0 T r h.
Proof.
move=> r_pos z hz; apply: (mk2_8_2_ball_U0 hz (_ : 0 < 2 * r)).
- by rewrite mulr_gt0.
- by rewrite /metric_closed_ball /= mdistxx.
Qed.

Section Restriction.
Variables (T : G) (r : R) (h : \bar R) (U : set X) (V : set (Loc U) -> \bar R).
Local Notation U0 := (mk2_8_2_U0 T r h).
Local Notation V' := (@allard_local_open_restrict R (m + k) m U U0 V).
Local Notation weight W Z := (@local_varifold_weight R (m + k) m W Z).
Local Notation variation W Z := (@allard_local_total_first_variation R (m + k) m W Z).
Local Notation tilt W Z := (@menne_local_tilt R m k T W Z).
Hypotheses (sub_U0 : U0 `<=` U) (is_V : @allard_local_varifold R (m + k) m U V).

(** Source for [mk2_8_2_restriction_agreement]: MK2, proof of the
    Lipschitz bound, p. 35, and Allard 3.1, 4.2: the varifold
    V' = V⌞(U_0 × G(n, m)) ∈ V_m(U_0) has the same weight, total first
    variation and tilt measure as V on the subsets of U_0, and the same
    upper densities and densities at the points of U_0. Supporting
    lemma. *)
Lemma mk2_8_2_restriction_agreement :
  [/\ forall S, S `<=` U0 -> weight U0 V' S = weight U V S,
    forall S, S `<=` U0 -> variation U0 V' S = variation U V S,
    forall S, S `<=` U0 -> tilt U0 V' S = tilt U V S,
    forall z, U0 z ->
      upper_metric_density m (weight U0 V') z = upper_metric_density m (weight U V) z &
    forall z c, U0 z -> partial_function_graph (metric_density m (weight U0 V')) z c <->
      partial_function_graph (metric_density m (weight U V)) z c].
Proof.
have open_U0 : open U0 by exact: mk2_8_2_U0_open.
have weight_eq S : S `<=` U0 -> weight U0 V' S = weight U V S.
  exact: allard_local_open_restrict_weight_agree.
split=> //.
- by move=> S sub_S; exact: (allard_local_open_restrict_variation sub_U0 open_U0 is_V sub_S).
- move=> S sub_S.
  rewrite /menne_local_tilt /menne_tilt_measure /measure_pushforward.
  apply: (allard_local_open_restrict_with_density open_U0 _ is_V).
  by move=> w hw; exact: sub_S.
- move=> z hz; apply: (@mk2_upper_density_local_agreement R X m _ _ U0 z open_U0 hz).
  exact: weight_eq.
- by move=> z c hz; exact: allard_local_open_restrict_density.
Qed.

(** Source for [mk2_8_2_restriction_bad_set]: MK2, proof of the
    Lipschitz bound, p. 35: if z ∈ C(T, 0, r, h) and 0 < ρ < 2r, then
    B(z, ρ) ⊆ U_0; hence B is unchanged when formed with V'. Supporting
    lemma. *)
Lemma mk2_8_2_restriction_bad_set (gamma : R) :
  0 < r ->
  menne_3_15_bad_set (weight U0 V') (variation U0 V') (tilt U0 V') (menne_cylinder T 0 r h)
    r gamma =
  menne_3_15_bad_set (weight U V) (variation U V) (tilt U V) (menne_cylinder T 0 r h) r gamma.
Proof.
move=> r_pos.
have [weight_eq variation_eq tilt_eq upper_eq _] := mk2_8_2_restriction_agreement.
have sub_C : menne_cylinder T 0 r h `<=` U0 by exact: mk2_8_2_cylinder_U0.
apply/seteqP; split=> z [hz [positive bad]].
- split; first exact: hz.
  split; first by rewrite -(upper_eq z (sub_C z hz)).
  case: bad=> [[rho [hrho hbad]] | [rho [hrho hbad]]].
  + left; exists rho; split; first exact: hrho.
    have sub_ball := mk2_8_2_ball_U0 hz (andP hrho).2.
    by rewrite -(weight_eq _ sub_ball) -(variation_eq _ sub_ball).
  + right; exists rho; split; first exact: hrho.
    have sub_ball := mk2_8_2_ball_U0 hz (andP hrho).2.
    by rewrite -(weight_eq _ sub_ball) -(tilt_eq _ sub_ball).
- split; first exact: hz.
  split; first by rewrite (upper_eq z (sub_C z hz)).
  case: bad=> [[rho [hrho hbad]] | [rho [hrho hbad]]].
  + left; exists rho; split; first exact: hrho.
    have sub_ball := mk2_8_2_ball_U0 hz (andP hrho).2.
    by rewrite (weight_eq _ sub_ball) (variation_eq _ sub_ball).
  + right; exists rho; split; first exact: hrho.
    have sub_ball := mk2_8_2_ball_U0 hz (andP hrho).2.
    by rewrite (weight_eq _ sub_ball) (tilt_eq _ sub_ball).
Qed.

End Restriction.

(** Source for [mk2_8_2_X_congr]: MK2, proof of the Lipschitz bound,
    p. 35: X and the requirement on f depend only on the densities at
    the points of A. Supporting lemma. *)
Lemma mk2_8_2_X_congr (mu nu : set X -> \bar R) (p : Hom E Em) (q : Hom E Ek) (A : set X)
    (Q : nat) (f : Em -> QQ Q) :
  (forall z, A z -> upper_metric_density m mu z = upper_metric_density m nu z) ->
  (forall z c, A z -> partial_function_graph (metric_density m mu) z c <->
    partial_function_graph (metric_density m nu) z c) ->
  mk2_8_2_X mu p A Q = mk2_8_2_X nu p A Q /\
  (mk2_8_2_f_requirement mu p q A f <-> mk2_8_2_f_requirement nu p q A f).
Proof.
move=> upper_eq density_eq.
have sum_eq x : nonnegative_sum (menne2012_fibre p A x) (upper_metric_density m mu) =
    nonnegative_sum (menne2012_fibre p A x) (upper_metric_density m nu).
  apply/eqP; rewrite eq_le; apply/andP; split; apply: nonnegative_sum_mono=> z [hz _].
  - by rewrite upper_eq.
  - by rewrite upper_eq.
have natural_eq z : A z -> menne2012_natural_density mu z <-> menne2012_natural_density nu z.
  move=> hz; split=> -[j hj]; exists j.
  - exact/(density_eq z _ hz).
  - exact/(density_eq z _ hz).
have X_eq : mk2_8_2_X mu p A Q = mk2_8_2_X nu p A Q.
  apply/seteqP; split=> x [image [sum natural]]; split=> //; split.
  - by rewrite -sum_eq.
  - by move=> z hz; apply/(natural_eq z hz.1); exact: natural.
  - by rewrite sum_eq.
  - by move=> z hz; apply/(natural_eq z hz.1); exact: natural.
split=> //; split=> requirement x z hx hz.
- by apply/(density_eq z _ hz.1); apply: requirement=> //; rewrite X_eq.
- by apply/(density_eq z _ hz.1); apply: requirement=> //; rewrite -X_eq.
Qed.

(** Source for [mk2_8_2_X_menne]: MK2, proof of the Lipschitz bound,
    p. 35: "In [Menne 2012, Lemma 5.7], the set X_1 is our X", since
    p[A] ⊆ B(0, r) and Σ_{z ∈ A(x)} Θ^m(‖V‖, z) = Q > 0 forces
    A(x) ≠ ∅. Supporting lemma. *)
Lemma mk2_8_2_X_menne (mu : set X -> \bar R) (T : G) (p : Hom E Em) (q : Hom E Ek)
    (r : R) (h : \bar R) (A : set X) (Q : nat) :
  mk2_8_2_projections T p q -> A `<=` menne_cylinder T 0 r h -> (0 < Q)%N ->
  mk2_8_2_X mu p A Q = menne2012_X1 mu p A r Q.
Proof.
move=> projections sub_A Q_pos.
have norms := mk2_8_2_projections_norms projections.
apply/seteqP; split=> x [image [sum natural]].
  split; last by split.
  have [z hz <-] := image.
  have [hzT _] := sub_A z hz.
  change (Nm (0 - p z) <= r); rewrite sub0r inner_normN -(norms z).1.
  by move: hzT; rewrite subr0.
split; last by split.
apply: contrapT=> no_point.
have empty : menne2012_fibre p A x = set0.
  by apply/seteqP; split=> z // [hz hpz]; apply: no_point; exists z.
move: sum; rewrite empty nonnegative_sum_empty=> /eqP.
by rewrite eqe eq_sym pnatr_eq0; move: Q_pos; rewrite lt0n => /negPf ->.
Qed.


(** Source for [mk2_8_2_weight_measure]: Allard 3.1, p. 429: the weight
    ‖V‖ of V ∈ V_m(U) is a measure. Supporting lemma. *)
Lemma mk2_8_2_weight_measure (U : set X) (V : set (Loc U) -> \bar R) :
  @allard_local_varifold R (m + k) m U V -> is_measure (local_varifold_weight V).
Proof.
move=> is_V.
apply: (@measure_pushforward_is_measure R GB X pi).
exact: (measure_pushforward_is_measure set_val is_V.1).
Qed.

(** Source for [mk2_8_2_restricted_hypotheses]: MK2, proof of the
    Lipschitz bound, p. 35: V' = V⌞(U_0 × G(n, m)) ∈ IV_m(U_0) satisfies
    the hypotheses of Menne (2012), Lemma 5.7, with δ_1 = ⋯ = δ_4 = δ,
    with m, n − m in place of m, n − m, and with γ in place of the
    parameter defining B. Supporting lemma. *)
Lemma mk2_8_2_restricted_hypotheses (Q : nat) (M delta epsilon gamma r : R) (h : \bar R)
    (T : G) (p : Hom E Em) (q : Hom E Ek) (U : set X) (V : set (Loc U) -> \bar R) :
  mk2_8_2_data Q M delta r h T p q V -> 0 < gamma <= epsilon ->
  menne2012_5_7_hypotheses (m + k) Q M delta delta delta delta epsilon p q
    (@allard_local_open_restrict R (m + k) m U (mk2_8_2_U0 T r h) V) gamma.
Proof.
move=> [[m2 k_pos r_pos h_pos h_large] projections [open_U sub_U0 _ integral_V bounded_V]
  [lower upper layer] total] gamma_range.
pose U0 := mk2_8_2_U0 T r h.
pose V' := @allard_local_open_restrict R (m + k) m U U0 V.
have open_U0 : open U0 by exact: mk2_8_2_U0_open.
have is_V := integral_V.1.
have [weight_eq variation_eq _ _ _] := mk2_8_2_restriction_agreement sub_U0 is_V.
have measure_mu := mk2_8_2_weight_measure is_V.
have sub_C : menne_cylinder T 0 r h `<=` U0 by exact: mk2_8_2_cylinder_U0.
have weight_le S : (local_varifold_weight V' S <= local_varifold_weight V S)%E.
  rewrite allard_local_open_restrict_weight.
  by apply: (measure_mono measure_mu)=> z [].
split.
- by split=> //; exact: leq_trans m2.
- by split=> //; exact: mk2_8_2_projections_menne.
- split; first exact: (allard_local_open_restrict_integral sub_U0 open_U0 integral_V).
  move=> K compact_K sub_K.
  rewrite (variation_eq _ sub_K).
  exact: bounded_V compact_K (subset_trans sub_K sub_U0).
- split.
  + by rewrite (weight_eq _ sub_C).
  + by rewrite (weight_eq _ sub_C).
  + exact: le_trans (weight_le _) layer.
  + exact: le_trans (weight_le _) total.
- exact: gamma_range.
Qed.

End LemmaSetting.

Arguments mk2_8_2_U0_open {R m k} T r h.
Arguments mk2_8_2_cylinder_U0 {R m k} T r h.
