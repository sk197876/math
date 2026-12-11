(** Federer (1969), 4.2.7, printed p. 405, third equation of the proof:
    whenever w in R^n,
      int_A [u_m(w + a)]^(-m) dL^n a = int_A (u_m)^(-m) dL^n = 2^n (n m).
    Federer combines u_m o tau_z = u_m for z in Z^n_n with the identity
    sum_(z in Z^n_n) alpha(x - z) = 1 for L^n almost all x, where alpha
    is the characteristic function of A. Here the same periodicity is used
    through the map which rotates each coordinate of the half-open cube
    [-1,1)^n by w_i modulo 2 and fixes the other points: it is a measure
    bijection of L^n (2.7.16, p. 134, coordinatewise from L^1), it maps
    each a in [-1,1)^n onto a point of w + a + Z^n_n, and A differs from
    [-1,1)^n by an L^n null set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric FiniteCoordinates ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialZeroExtension MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureFiniteClosure BorelRegularMeasureUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralAlmostEquality MeasureSubsetIntegral MeasurePushforward
  MeasureBijectionUP MeasureBijectionIntegralTransport TopologicalBorel
  LebesgueScalarMeasure EuclideanLebesgueTranslation
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes CubicalSkeletonParity
  CubicalRetraction CubicalRetractionSymmetry CubicalRetractionSignedPermutation
  CubicalRetractionIntegralWeight CubicalRetractionIntegralSimplex
  CubicalRetractionIntegralCube.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarRotation.
Variable R : realType.
Local Notation L1 := (@lebesgue_scalar_measure R).
Implicit Types (c s t : R).

(** Source for [cubical_rotation]: for 0 <= c < 2, the rotation of the
    half-open interval [-1,1) by c modulo 2, extended by the identity
    outside [-1,1); the coordinate maps of the periodicity argument in
    the proof of Federer 4.2.7, p. 405. *)
Definition cubical_rotation c t : R :=
  if (-1 <= t) && (t < 1 - c) then c + t
  else if (1 - c <= t) && (t < 1) then (c - 2) + t else t.

(** Source for [cubical_rotation_inverse]: the inverse rotation;
    supporting Federer 4.2.7, p. 405. *)
Definition cubical_rotation_inverse c s : R :=
  if (-1 + c <= s) && (s < 1) then - c + s
  else if (-1 <= s) && (s < -1 + c) then (2 - c) + s else s.

(** Source for [cubical_rotationK]: the inverse rotation undoes the
    rotation; supporting Federer 4.2.7, p. 405. *)
Lemma cubical_rotationK c : 0 <= c -> c < 2 ->
  cancel (cubical_rotation c) (cubical_rotation_inverse c).
Proof.
move=> hc0 hc2 t; rewrite /cubical_rotation.
by case: ifPn=> ?; [|case: ifPn=> ?]; rewrite /cubical_rotation_inverse;
  repeat case: ifPn=> ?; lra.
Qed.

(** Source for [cubical_rotationKV]: the rotation undoes the inverse
    rotation; supporting Federer 4.2.7, p. 405. *)
Lemma cubical_rotationKV c : 0 <= c -> c < 2 ->
  cancel (cubical_rotation_inverse c) (cubical_rotation c).
Proof.
move=> hc0 hc2 t; rewrite /cubical_rotation_inverse.
by case: ifPn=> ?; [|case: ifPn=> ?]; rewrite /cubical_rotation;
  repeat case: ifPn=> ?; lra.
Qed.

(** Source for [cubical_rotation_range]: the rotation maps [-1,1) onto
    itself and its complement onto itself; supporting Federer 4.2.7,
    p. 405. *)
Lemma cubical_rotation_range c t : 0 <= c -> c < 2 ->
  (-1 <= cubical_rotation c t < 1) = (-1 <= t < 1).
Proof.
move=> hc0 hc2; rewrite /cubical_rotation.
by repeat case: ifPn=> ?; apply/idP/idP=> ?; lra.
Qed.

(** Source for [cubical_rotation_shift]: on [-1,1) the rotation is the
    translation by c or by c - 2; supporting Federer 4.2.7, p. 405. *)
Lemma cubical_rotation_shift c t : 0 <= c -> c < 2 -> -1 <= t < 1 ->
  cubical_rotation c t = c + t \/ cubical_rotation c t = (c - 2) + t.
Proof.
move=> hc0 hc2 ht; rewrite /cubical_rotation.
case: ifPn=> ?; first by left.
by case: ifPn=> ?; [right|lra].
Qed.

(** Source for [cubical_rotation_pushforward]: the rotation preserves
    L^1, because it translates the two intervals [-1,1-c) and [1-c,1)
    and fixes the complement of [-1,1) (2.1.2, p. 54, and 2.7.16,
    p. 134); supporting Federer 4.2.7, p. 405. *)
Lemma cubical_rotation_pushforward c : 0 <= c -> c < 2 ->
  measure_pushforward (cubical_rotation c) L1 = L1.
Proof.
move=> hc0 hc2; apply: funext=> S; rewrite /measure_pushforward.
have hL := lebesgue_scalar_is_measure R.
have hr := lebesgue_scalar_borel_regular R.
have hI (a b : R) : measure_measurable L1 [set t : R | a <= t < b].
  have -> : [set t : R | a <= t < b] = [set t | a <= t] `&` [set t | t < b].
    by apply/seteqP; split=> t /=; [move/andP|move=> [-> ->]].
  apply: (measure_measurable_intersection hL).
    apply: (borel_regular_borel_measurable hL hr).
    by apply: closed_borel_set; exact: closed_ge.
  apply: (borel_regular_borel_measurable hL hr).
  by apply: open_borel_set; exact: open_lt.
have htr (d : R) (Z : set R) : L1 ((fun t => d + t) @^-1` Z) = L1 Z.
  exact: (congr1 (fun mu => mu Z) (measure_bijection_pushforward
    (lebesgue_scalar_translation d))).
have e1 : cubical_rotation c @^-1` S `&` [set t : R | -1 <= t < 1 - c] =
    (fun t => c + t) @^-1` (S `&` [set t : R | -1 + c <= t < 1]).
  apply/seteqP; split=> t /= [ht hm].
    by move: ht; rewrite /cubical_rotation hm /= => ht; split=> //; lra.
  have hm' : -1 <= t < 1 - c by lra.
  by split=> //; rewrite /cubical_rotation hm'.
have e2 : (cubical_rotation c @^-1` S `\` [set t : R | -1 <= t < 1 - c])
    `&` [set t : R | 1 - c <= t < 1] =
    (fun t => (c - 2) + t) @^-1` ((S `\` [set t : R | -1 + c <= t < 1])
      `&` [set t : R | -1 <= t < -1 + c]).
  apply/seteqP; split=> t /=.
    move=> [[ht hm1] hm2].
    have hf : ((-1 <= t) && (t < 1 - c)) = false by apply/negbTE; lra.
    move: ht; rewrite /cubical_rotation hf hm2 /= => ht.
    by split; [split=> //|]; lra.
  move=> [[ht hn1] hn2].
  have hm2 : 1 - c <= t < 1 by lra.
  have hf : ((-1 <= t) && (t < 1 - c)) = false by apply/negbTE; lra.
  split=> //; split; last by apply/negP; rewrite hf.
  by rewrite /cubical_rotation hf hm2.
have e3 : (cubical_rotation c @^-1` S `\` [set t : R | -1 <= t < 1 - c])
    `\` [set t : R | 1 - c <= t < 1] =
    (S `\` [set t : R | -1 + c <= t < 1]) `\` [set t : R | -1 <= t < -1 + c].
  apply/seteqP; split=> t /= [[ht hm1] hm2].
    have hf1 : ((-1 <= t) && (t < 1 - c)) = false by apply/negbTE/negP.
    have hf2 : ((1 - c <= t) && (t < 1)) = false by apply/negbTE/negP.
    move: ht; rewrite /cubical_rotation hf1 hf2 => ht.
    by split; [split=> //|]; lra.
  have hf1 : ((-1 <= t) && (t < 1 - c)) = false by apply/negbTE; lra.
  have hf2 : ((1 - c <= t) && (t < 1)) = false by apply/negbTE; lra.
  split; [split|].
  - by rewrite /cubical_rotation hf1 hf2.
  - by apply/negP; rewrite hf1.
  - by apply/negP; rewrite hf2.
rewrite (hI (-1) (1 - c) (cubical_rotation c @^-1` S)).
rewrite (hI (1 - c) 1 (cubical_rotation c @^-1` S `\` _)).
rewrite [RHS](hI (-1 + c) 1 S) (hI (-1) (-1 + c) (S `\` _)).
by rewrite e1 e2 e3 !htr.
Qed.

(** Source for [cubical_rotation_bijection]: the rotation is a measure
    bijection of L^1 onto itself (2.6.5, p. 120, and 2.7.16, p. 134);
    supporting Federer 4.2.7, p. 405. *)
Lemma cubical_rotation_bijection c : 0 <= c -> c < 2 ->
  is_measure_bijection L1 L1 (cubical_rotation c)
    (cubical_rotation_inverse c).
Proof.
move=> hc0 hc2; constructor; [exact: cubical_rotationK |
  exact: cubical_rotationKV |].
exact: cubical_rotation_pushforward.
Qed.

End ScalarRotation.

Section PeriodicIntegral.
Variable R : realType.
Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation A := (@cubical_unit_cube R n).
Local Notation f := (@cubical_weight_power R n).
Local Notation ext := (partial_function_zero_extension
  (0 : extended_real_line R)).
Local Notation total := partial_function_total.

(** Source for [cubical_half_open_cube]: the half-open cube [-1,1)^n;
    supporting Federer 4.2.7, p. 405. *)
Definition cubical_half_open_cube : set E :=
  [set x | forall i, -1 <= x i < 1].

Local Notation A' := cubical_half_open_cube.

(** Source for [cubical_half_open_cube_sub]: [-1,1)^n is contained in
    A; supporting Federer 4.2.7, p. 405. *)
Lemma cubical_half_open_cube_sub : A' `<=` A.
Proof.
move=> x hx i; have /andP [h1 h2] := hx i.
by rewrite ler_norml h1 ltW.
Qed.

(** Source for [cubical_cube_boundary_null]: A ~ [-1,1)^n is contained
    in the union of the faces {x in A : x_i = 1}, which are L^n null by
    2.7.16, p. 135; supporting Federer 4.2.7, p. 405. *)
Lemma cubical_cube_boundary_null : Leb (A `\` A') = 0%E.
Proof.
pose box (i : 'I_n) :=
  [set x : E | forall j, (if j == i then 1 else -1) <= x j <= 1].
have hbox i : Leb (box i) = 0%E.
  rewrite (@euclidean_closed_box R n (fun j => if j == i then 1 else -1)
    (fun _ => 1)); first by rewrite (bigD1 i) //= eqxx subrr mul0r.
  by move=> j; case: eqP=> _; lra.
apply: (measure_null_subset hLeb _ (measure_null_countable_union hLeb
  (countableP [set: 'I_n]) (fun i _ => hbox i))).
move=> x [hA hA'].
have [i hi] : exists i, ~ (-1 <= x i < 1) by apply/existsNP.
have hxi : x i = 1 by have := hA i; rewrite ler_norml; lra.
exists i=> // j; have := hA j; rewrite ler_norml.
by case: eqP=> [->|_] //; rewrite hxi lexx.
Qed.

(** Source for [cubical_half_open_cube_measurable]: [-1,1)^n is L^n
    measurable, as A without an L^n null set (2.1.2, p. 54); supporting
    Federer 4.2.7, p. 405. *)
Lemma cubical_half_open_cube_measurable : measure_measurable Leb A'.
Proof.
have -> : A' = A `\` (A `\` A').
  apply/seteqP; split=> x hx.
    split; first exact: cubical_half_open_cube_sub.
    by move=> [_ /(_ hx)].
  by move: hx=> [hA hn]; apply: contrapT=> h; apply: hn.
apply: (measure_measurable_difference hLeb
  (@cubical_unit_cube_measurable R n)).
exact: (measure_null_measurable hLeb cubical_cube_boundary_null).
Qed.

(** Source for [cubical_cube_zero_extension_almost]: zero extensions to
    A and to [-1,1)^n agree L^n almost everywhere; supporting Federer
    4.2.7, p. 405. *)
Lemma cubical_cube_zero_extension_almost (G : E -> extended_real_line R) :
  measure_almost_equal Leb (ext A' (total G)) (ext A (total G)).
Proof.
apply: (measure_null_subset hLeb _ cubical_cube_boundary_null)=> x hx.
apply: contrapT=> hn; apply: hx.
case: (pselect (A' x))=> h'.
  exists (G x); split; apply/partial_function_zero_extension_graph;
    left; split=> //.
  exact: cubical_half_open_cube_sub.
exists 0%E; split; apply/partial_function_zero_extension_graph;
  right; split=> //.
by move=> hA; apply: hn.
Qed.

(** Source for [cubical_weight_power_even_shift]: u_m(y + z) = u_m(y)
    whenever all coordinates of z are even integers, Federer 4.2.6,
    p. 404 (u_m o tau_z = u_m for z in Z^n_n). *)
Lemma cubical_weight_power_even_shift m (y z : E) :
  (forall i, cubical_even (z i)) -> f m (y + z) = f m y.
Proof.
move=> hz; rewrite /cubical_weight_power /cubical_retraction_weight.
have -> : (fun i => cubical_even_distance ((y + z) i)) =
    (fun i => cubical_even_distance (y i)).
  apply: funext=> i; rewrite ffunE.
  exact: (cubical_even_distance_shift (y i) (hz i)).
by [].
Qed.

(** Source for [cubical_periodic_weight_integral]: the third equation of
    the proof of Federer 4.2.7, p. 405: whenever w in R^n,
    int_A [u_m(w + a)]^(-m) dL^n a = int_A (u_m)^(-m) dL^n = 2^n (n m). *)
Theorem cubical_periodic_weight_integral m (w : E) : (m <= n)%N ->
  is_measure_subset_integral Leb A (total (fun a => f m (w + a)))
    ((2 ^ n * 'C(n, m))%:R%:E).
Proof.
move=> hmn.
pose c (i : 'I_n) := w i - cubical_even_round (w i - 1).
have hc0 i : 0 <= c i.
  by have [h1 h2] := cubical_even_round_bounds (w i - 1); rewrite /c; lra.
have hc2 i : c i < 2.
  by have [h1 h2] := cubical_even_round_bounds (w i - 1); rewrite /c; lra.
pose Phi := euclidean_coordinatewise_map
  (fun i => @cubical_rotation R (c i)).
pose Psi := euclidean_coordinatewise_map
  (fun i => @cubical_rotation_inverse R (c i)).
have hbij : is_measure_bijection Leb Leb Phi Psi.
  apply: euclidean_coordinatewise_bijection=> i.
  exact: cubical_rotation_bijection.
have hAv := cubical_cube_weight_integral R hmn.
have hA'v : is_measure_subset_integral Leb A' (total (f m))
    ((2 ^ n * 'C(n, m))%:R%:E).
  apply: (measure_integral_almost_equal hLeb hAv).
  rewrite /measure_almost_equal partial_function_agreement_sym.
  exact: cubical_cube_zero_extension_almost.
have h1 := (measure_bijection_integral_iff hLeb hbij _ _).2 hA'v.
have he2 : cubical_even (2 : R) by apply/cubical_evenP; exists 1%Z;
  rewrite mulr1.
have h2 : is_measure_integral Leb (ext A' (total (fun a => f m (w + a))))
    ((2 ^ n * 'C(n, m))%:R%:E).
  apply: (measure_integral_graph_equivalent _ h1)=> x z.
  have hPx i : Phi x i = cubical_rotation (c i) (x i).
    by rewrite /Phi /euclidean_coordinatewise_map ffunE.
  have hPhi : A' (Phi x) = A' x.
    by apply: propext; split=> h i; have := h i;
      rewrite hPx cubical_rotation_range.
  have hf : A' x -> f m (Phi x) = f m (w + x).
    move=> hx.
    have hz i : cubical_even ((Phi x - (w + x)) i).
      rewrite !ffunE.
      have hre := cubical_even_opp (cubical_even_round_even (w i - 1)).
      case: (cubical_rotation_shift (hc0 i) (hc2 i) (hx i))=> ->.
        have -> : c i + x i - (w i + x i) =
            - cubical_even_round (w i - 1) by rewrite /c; lra.
        exact: hre.
      have -> : c i - 2 + x i - (w i + x i) =
          - cubical_even_round (w i - 1) + - 2 by rewrite /c; lra.
      exact: (cubical_even_add hre (cubical_even_opp he2)).
    by rewrite -[Phi x](subrK (w + x)) addrC
      (cubical_weight_power_even_shift m (w + x) hz).
  rewrite /= !partial_function_zero_extension_graph /= hPhi.
  case: (pselect (A' x))=> hx; last by tauto.
  by rewrite (hf hx); tauto.
apply: (measure_integral_almost_equal hLeb h2).
exact: cubical_cube_zero_extension_almost.
Qed.

End PeriodicIntegral.
