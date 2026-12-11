(** Allard (1972), 4.6(1), printed p. 438, for an open set U of R^n;
    blueprint al:4.6(1) with M = U. If U is open, f ∈ D(U, R),
    V ∈ V_k(U), spt ‖V‖ ⊆ {x : f(x) = 0} and ‖δV‖ is a Radon measure on
    U, then im S ⊆ ker Df(x) for V almost all (x, S) ∈ G_k(U).

    Representation, as in [AllardSliceVariationStatement]. A varifold V
    in U is a Radon measure on the metric subspace π^{-1}[U] of G_k(R^n)
    ([allard_local_varifold]); ‖V‖ is the weight over R^n of its ambient
    image, so that spt ‖V‖ is U ∩ spt ‖V‖ with the support over R^n;
    “‖δV‖ is a Radon measure on U” means that
    [allard_local_total_first_variation] is finite on the compact subsets
    of U. A member f of D(U, R) is a map f : R^n → R of class ∞ on U
    whose support Clos {x : f(x) ≠ 0} is a compact subset of U; Df is
    its differential on U.

    Proof. The extension of f by zero is of class ∞ on R^n, since f
    vanishes on the open set R^n ~ spt f. The localisation
    [allard_radial_local_varifold] gives a varifold W in R^n with Radon
    ‖δW‖ which agrees with V over an open set H with spt f ⊆ H ⊆ U. The
    supports of ‖W‖ and ‖V‖ agree in H, so [allard_4_6_1] applies to W
    and f. Off H the differential of f vanishes, and over H the measures
    V and W agree. This localisation is a route difference from the
    blueprint, which runs the proof of 4.6(1) in U directly; the
    computation is that of [allard_4_6_1]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm HilbertFormCompactness Hom RealNormUP NormDifferentialUP NormRegularity
  NormRegularityOperations
  NormRegularityLocal NormDifferentialLocal NormDifferentialDirectional
  NormBoundedLinearTopology FiniteNormEquivalence NormClassOneUP MeasureUP MeasureAlmostUP
  MeasurePushforward MeasureSupportUP MeasureSupport MeasureSupportLaws MetricSubsetBackground
  RealMetricBackground MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardLocalVarifolds AllardLocalFirstVariation AllardRadialLocalVarifold
  AllardZeroSetTangency.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ZeroSetTangencyOpen.
Variable R : realType.
Variables n k : nat.
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).

(** Source for [open_norm_domain_interior]: Federer 2.2.1, p. 60, and
    3.1.1, p. 209: each point of an open subset of R^n is an interior
    point in the norm sense. Supporting lemma. *)
Lemma open_norm_domain_interior (U : set X) a :
  open U -> U a -> norm_domain_interior N U a.
Proof.
move=> open_U Ua; apply: (norm_domain_interior_neighbourhood hN U a).2.
apply: (inner_real_norm_same_nbhs P a U).1.
exact: open_nbhs_nbhs.
Qed.

(** Source for [test_function_zero_extension_class]: Federer 4.1.1,
    p. 345: the extension by zero of a member of D(U) is of class ∞ on
    R^n, because it vanishes on the open set R^n ~ spt f. Supporting
    lemma. *)
Lemma test_function_zero_extension_class (U : set X) (f : E -> R^o) :
  open U -> norm_class_all_orders hN hAbs U f ->
  closure [set x : X | f x != 0] `<=` U ->
  norm_class_all_orders hN hAbs setT f.
Proof.
move=> open_U class_f spt_U j.
pose C := closure [set x : X | f x != 0].
have open_off : open (~` C) := closed_openC (@closed_closure X _).
apply: norm_class_local=> a _.
case: (pselect (U a))=> Ua.
  by exists U; split=> //; split=> //; exact: class_f j.
exists (~` C); split; first by move=> Ca; exact: Ua (spt_U a Ca).
split=> //.
apply: (@norm_class_domain_agreement R E R^o N abs hN hAbs (~` C) (fun _ => 0) f).
  move=> x off_x; apply/esym/eqP/negPn/negP=> fx; apply: off_x.
  exact: (@subset_closure X _ x fx).
exact: (norm_class_constant hN hAbs 0 j (fun x hx => open_norm_domain_interior open_off hx)).
Qed.

(** Source for [support_open_agreement]: Federer 2.2.1, p. 60: two
    measures which agree on the subsets of an open set H have the same
    support in H. Supporting lemma. *)
Lemma support_open_agreement (mu nu : set X -> \bar R) (H : set X) x :
  is_measure mu -> is_measure nu -> open H -> H x ->
  (forall A, A `<=` H -> mu A = nu A) ->
  measure_support mu x -> measure_support nu x.
Proof.
move=> measure_mu measure_nu open_H Hx agree spt_x.
apply/(measure_support_neighborhood_law (measure_support_specification nu) x).
move=> G open_G Gx nuG.
apply: ((measure_support_neighborhood_law (measure_support_specification mu) x).1 spt_x
  (G `&` H) (openI open_G open_H) (conj Gx Hx)).
rewrite agree; last by move=> y [].
apply/eqP; rewrite eq_le (measure_nonnegative measure_nu) andbT -nuG.
by apply: (measure_mono measure_nu)=> y [].
Qed.

Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation ambient V := (@allard_local_to_ambient R n k U V).
Local Notation local_variation V := (@allard_local_total_first_variation R n k U V).

(** Source for [allard_4_6_1_open]: Allard 4.6(1), p. 438, blueprint
    al:4.6(1) with M = U: “Suppose f ∈ D(U), V ∈ V_k(U),
    spt ‖V‖ ⊆ {x : f(x) = 0}, and ‖δV‖ is a Radon measure on U. Then
    im S ⊆ ker Df(x) for V almost all (x, S) ∈ G_k(U).” Direct
    formalisation for an open subset U of R^n. *)
Theorem allard_4_6_1_open (V : set L -> \bar R) (f : E -> R^o)
    (Df : E -> Hom E R^o) :
  open U -> @allard_local_varifold R n k U V ->
  (forall C : set X, compact C -> C `<=` U -> (local_variation V C < +oo)%E) ->
  norm_class_all_orders hN hAbs U f ->
  (forall x, U x -> has_norm_differential N abs U f x (Df x)) ->
  compact (closure [set x : X | f x != 0]) -> closure [set x : X | f x != 0] `<=` U ->
  (forall x, U x -> measure_support (varifold_weight (ambient V)) x -> f x = 0) ->
  measure_almost_everywhere V
    [set z : L | forall w : E, Df (set_val z).1 ((set_val (set_val z).2 : Hom E E) w) = 0].
Proof.
move=> open_U local_V finite_V class_f diff_f compact_spt spt_U zero_f.
pose C := closure [set x : X | f x != 0].
have class_fT := test_function_zero_extension_class open_U class_f spt_U.
have [D field_D] := (norm_class_firstP hN hAbs setT f).1 (class_fT 1%N).
have diff_D x : has_norm_differential N abs setT f x (D x).
  exact: (norm_class_one_differential (a := x) field_D I).
have D_Df x : U x -> D x = Df x.
  move=> Ux; apply: (norm_differential_unique hN hAbs _ (diff_f x Ux)).
  exact: (norm_differential_restrict (fun _ _ => I) (open_norm_domain_interior open_U Ux)
    (diff_D x)).
have [W [H [varifold_W radon_W [open_H [C_H H_U]] W_ambient [weight_W _]]]] :=
  allard_radial_local_varifold local_V open_U compact_spt spt_U finite_V.
have [measure_V _] := local_V.
have measure_ambient : is_measure (ambient V).
  exact: (measure_pushforward_is_measure set_val measure_V).
have zero_W x : measure_support (varifold_weight W) x -> f x = 0.
  move=> spt_x; apply/eqP/negPn/negP=> fx.
  have Hx : H x := C_H x (@subset_closure X _ x fx).
  move/eqP: fx; apply; apply: (zero_f x (H_U x Hx)).
  exact: (support_open_agreement (allard_3_1 varifold_W).1
    (measure_pushforward_is_measure pi measure_ambient) open_H Hx weight_W spt_x).
have ae_W := allard_4_6_1 class_fT diff_D compact_spt varifold_W zero_W radon_W.
rewrite /measure_almost_everywhere in ae_W.
pose Q := [set z : GB | forall w : E, D z.1 ((set_val z.2 : Hom E E) w) = 0].
have bad_sub : ~` [set z : L | forall w : E,
    Df (set_val z).1 ((set_val (set_val z).2 : Hom E E) w) = 0] `<=`
    set_val @^-1` (pi @^-1` H `&` ~` Q).
  move=> z bad; have Uz : U (set_val z).1 := set_valP z.
  have DDf := D_Df _ Uz.
  split.
  - case: (pselect (H (set_val z).1))=> // notH.
    exfalso; apply: bad=> w; rewrite -DDf.
    rewrite (differential_zero_off_support diff_D compact_spt); first by [].
    by move=> Cz; apply: notH; exact: C_H.
  - by move=> Qz; apply: bad=> w; rewrite -DDf; exact: Qz w.
apply/eqP; rewrite eq_le (measure_nonnegative measure_V) andbT.
apply: (le_trans (measure_mono measure_V bad_sub)).
have -> : V (set_val @^-1` (pi @^-1` H `&` ~` Q)) = W (pi @^-1` H `&` ~` Q).
  by rewrite W_ambient // => z [].
have sub_Q : pi @^-1` H `&` ~` Q `<=` ~` Q by move=> z [].
have [measure_W _] := varifold_W.
apply: (le_trans (measure_mono measure_W sub_Q)).
by move: ae_W; rewrite -/Q=> ->.
Qed.

End ZeroSetTangencyOpen.
