(** Allard (1972), 4.3(2), printed p. 435; blueprint al:4.3
    (sections2to5.tex), for a varifold V in an open subset W of R^n whose
    total first variation ‖δV‖ is finite on the compact subsets of W.
    There is a function η with |η| ≤ 1, |η(x)| = 1 for ‖δV‖ almost all x,
    whose scalar components are ‖δV‖ measurable, and with
      δV(g) = ∫ g(x) • η(x) d‖δV‖ x
    for every test field g with compact support in W
    ([allard_4_3_2_open]); two such functions agree ‖δV‖ almost
    everywhere ([allard_4_3_2_open_unique]). The function η(V; ·) of
    Allard is [allard_local_eta], a chosen function with these properties.

    Representation, as in [AllardSuperlevelVariationOpen]. ‖δV‖ is
    [allard_local_total_first_variation]; for a test field g and a compact
    set D ⊆ W with spt g ⊆ interior D, δV(g) is δ(V_D)(g), where V_D is
    the compact cut [allard_local_base_cut] of V over D; by 4.2 the value
    does not depend on D ([allard_local_polar_field]).

    Divergences (proof route). The blueprint applies Federer 4.1.5 to the
    distribution δV on D(W, R^n). Here W is exhausted by compact sets
    C_1 ⊆ C_2 ⊆ … ([slice_compact_exhaustion]); for each j the radial
    localisation [allard_radial_local_varifold] gives a varifold W_j in
    R^n which agrees with V, and ‖δW_j‖ with ‖δV‖, over an open set
    containing C_j, and [allard_4_3_2] gives the field η_j of W_j. The
    field η is η_j on interior C_j \ interior C_{j-1}. The fields η_i and
    η_j agree ‖δV‖ almost everywhere on interior C_i by a local form of
    the uniqueness in 4.3 ([allard_4_3_2_local_unique]): a field which
    represents δW on the test fields with support in an open set G agrees
    on G with the field of [allard_4_3_2], because the field glued from
    the two represents δW on all test fields; the latter follows from
    Lebesgue's bounded convergence theorem (Federer 2.4.9, p. 85) applied
    to cut-off functions φ_j with φ_j ↑ 1 on G, and the uniqueness on R^n
    ([allard_4_3_2_unique]) concludes. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality functions reals constructive_ereal topology normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities InnerProductUP Bilinear HilbertFormCompactness Hom
  RealMetricBackground MetricSubsetBackground NormDifferentialUP NormRegularity
  NormDifferentialScalarProduct
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages MeasureUP MeasureBasic
  MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic MeasureAlmostOnCover
  MeasureRestriction MeasurableFunctionUP MeasurableTotalBasic
  MeasurableRestrictionTransfer RestrictedFunctionMeasurability MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic RadonMeasureUP
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum RealErrorOrderLimit
  ExtendedRealBoundsUP MeasureFamilySupremum MeasureFamilySupremumUP
  CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardFirstVariation AllardFirstVariationFunctional AllardFirstVariationRepresentation
  AllardFirstVariationUniqueness AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalIntegralAgreement AllardRadialSmoothLocalisation AllardRadialLocalVarifold
  AllardSuperlevelVariation AllardSuperlevelVariationOpen AllardSliceVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AlmostOn.
Variables (R : realType) (T : choiceType) (Y : topologicalType).

(** Source for [almost_everywhere_onE]: Federer 2.3.1, p. 72: a property
    holds μ almost everywhere on A if and only if the implication "x ∈ A
    implies the property" holds μ almost everywhere. Supporting lemma. *)
Lemma almost_everywhere_onE (mu : set T -> \bar R) (A Q : set T) :
  measure_almost_everywhere_on mu A Q =
  measure_almost_everywhere mu [set x | A x -> Q x].
Proof.
rewrite /measure_almost_everywhere_on /measure_almost_everywhere.
congr (mu _ = 0); apply/seteqP; split=> x /=.
- by move=> [Ax nQx] h; exact: nQx (h Ax).
- move=> h; split; last by move=> Qx; apply: h=> _.
  by apply: contrapT=> nAx; apply: h=> Ax; exact: False_ind (nAx Ax).
Qed.

(** Source for [local_piecewise_measurable]: Federer 2.3.2, p. 73, and
    2.1.2, p. 54: if A is μ measurable, f is μ ⌞ A measurable and g is μ
    measurable, then the function equal to f on A and to g off A is μ
    measurable. Supporting lemma. *)
Lemma local_piecewise_measurable (mu : set T -> \bar R) (A : set T) (f g : T -> Y) :
  is_measure mu -> measure_measurable mu A ->
  is_measure_measurable_function (measure_restrict mu A) (partial_function_total f) ->
  is_measure_measurable_function mu (partial_function_total g) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => if pselect (A x) then f x else g x)).
Proof.
move=> measure_mu measurable_A measurable_f measurable_g; constructor.
  rewrite partial_function_total_domain; exact: measure_almost_everywhere_true.
move=> O open_O; rewrite partial_function_total_preimage.
have -> : (fun x => if pselect (A x) then f x else g x) @^-1` O =
    ((f @^-1` O) `&` A) `|` ((g @^-1` O) `\` A).
  apply/seteqP; split=> x; rewrite /preimage /=; case: (pselect (A x))=> Ax.
  - by move=> Ox; left.
  - by move=> Ox; right.
  - by move=> [[Ox _]|[_ nAx]] //; exact: False_ind (nAx Ax).
  - by move=> [[_ Ax']|[Ox _]] //; exact: False_ind (Ax Ax').
have fO := measurable_function_open_preimage measurable_f open_O.
have gO := measurable_function_open_preimage measurable_g open_O.
rewrite !partial_function_total_preimage in fO gO.
apply: (@measure_measurable_union R T mu measure_mu).
- exact: (measurable_restriction_intersection_transfer measure_mu measurable_A fO).
- exact: (@measure_measurable_difference R T mu measure_mu _ _ gO measurable_A).
Qed.

End AlmostOn.

Section LocalUniqueness.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation S := (real_line_metric R).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation rt := real_total_integrand.
Local Notation dV V := (total_first_variation V).
Local Notation spt g := (closure [set y : X | g y <> 0]).

(** Source for [allard_open_polar_representation]: Allard 4.3(2),
    p. 435, restricted to an open set G ⊆ R^n: |η| ≤ 1, the scalar
    components of η are ‖δV‖ ⌞ G measurable, and
    δV(g) = ∫ g(x) • η(x) d‖δV‖ x for the test fields g with spt g ⊆ G.
    Definition. *)
Definition allard_open_polar_representation (V : set GB -> \bar R) (G : set X)
    (eta : E -> E) : Prop :=
  [/\ forall x, N (eta x) <= 1,
    forall v : E, is_measure_measurable_function (measure_restrict (dV V) G)
      (rt (fun x : X => dot v (eta x))) &
    forall g Dg, is_first_variation_test_field setT g Dg -> spt g `<=` G ->
      is_measure_integral (dV V) (rt (fun x : X => dot (g x) (eta x)))
        (first_variation V Dg)%:E].

(** Source for [open_polar_representation_global]: a field with the
    property 4.3(2) on R^n has it on every open set. Supporting lemma. *)
Lemma open_polar_representation_global (V : set GB -> \bar R) (G : set X) (eta : E -> E) :
  is_varifold V -> (forall x, N (eta x) <= 1) ->
  (forall v : E, is_measure_measurable_function (dV V) (rt (fun x : X => dot v (eta x)))) ->
  (forall g Dg, is_first_variation_test_field setT g Dg ->
    is_measure_integral (dV V) (rt (fun x : X => dot (g x) (eta x)))
      (first_variation V Dg)%:E) ->
  allard_open_polar_representation V G eta.
Proof.
move=> varifold_V bound measurable rep; split=> // [v|g Dg test_g _]; last exact: rep.
exact: (measurable_function_for_restricted_measure
  (total_first_variation_is_measure varifold_V) _ (measurable v)).
Qed.

(** Source for [open_polar_representation_transfer]: Allard 4.2, p. 435
    ([slice_first_variation_locality]): if two varifolds agree over an
    open set G and so do their total first variations, a field with the
    property 4.3(2) on G for one of them has it for the other. Supporting
    lemma. *)
Lemma open_polar_representation_transfer (Z Z' : set GB -> \bar R) (G : set X)
    (eta : E -> E) :
  is_varifold Z -> is_varifold Z' ->
  is_radon_measure (dV Z) -> is_radon_measure (dV Z') -> open G ->
  (forall A, A `<=` pi @^-1` G -> Z A = Z' A) ->
  (forall A, A `<=` G -> dV Z A = dV Z' A) ->
  allard_open_polar_representation Z G eta -> allard_open_polar_representation Z' G eta.
Proof.
move=> varifold_Z varifold_Z' radon_Z radon_Z' open_G same same_delta
  [bound measurable rep].
have restrictE : measure_restrict (dV Z) G = measure_restrict (dV Z') G.
  by apply: funext=> A; apply: same_delta=> x [].
split=> // [v|g Dg test_g spt_g]; first by rewrite -restrictE.
rewrite -(slice_first_variation_locality varifold_Z varifold_Z' open_G same test_g spt_g).
have off_G x : ~ G x -> dot (g x) (eta x) = 0.
  move=> nGx; rewrite (test_field_zero_off_support (fun h => nGx (spt_g x h))).
  exact: (bil0l (inner_bilinear P)).
apply/(allard_local_integral_agreement (total_first_variation_is_measure varifold_Z)
  (total_first_variation_is_measure varifold_Z') (radon_open_measurable radon_Z open_G)
  (radon_open_measurable radon_Z' open_G) same_delta off_G).
exact: rep.
Qed.

(** Source for [open_polar_representation_glue]: Allard 4.3, p. 435, the
    uniqueness of η(V; ·), localised to an open set G: if η represents δV
    on the test fields with support in G and η₀ is a field of
    [allard_4_3_2], then η = η₀ at ‖δV‖ almost all points of G. The field
    equal to η on G and to η₀ off G represents δV on all test fields: for
    cut-off functions φ_j with φ_j = 1 on C_j, where C_1 ⊆ C_2 ⊆ … exhaust
    G, the integrals of g • η₀ + φ_j g • η − φ_j g • η₀ equal δV(g), and
    Lebesgue's bounded convergence theorem (Federer 2.4.9, p. 85) passes to
    the limit. Supporting lemma. *)
Lemma open_polar_representation_glue (V : set GB -> \bar R) (G : set X)
    (eta eta0 : E -> E) :
  is_varifold V -> is_radon_measure (dV V) -> open G ->
  allard_open_polar_representation V G eta ->
  (forall x, N (eta0 x) <= 1) ->
  (forall v : E, is_measure_measurable_function (dV V) (rt (fun x : X => dot v (eta0 x)))) ->
  (forall g Dg, is_first_variation_test_field setT g Dg ->
    is_measure_integral (dV V) (rt (fun x : X => dot (g x) (eta0 x)))
      (first_variation V Dg)%:E) ->
  measure_almost_everywhere_on (dV V) G [set x | eta x = eta0 x].
Proof.
move=> varifold_V radon_V open_G [bound measurable rep] bound0 measurable0 rep0.
have measure_mu := total_first_variation_is_measure varifold_V.
have measurable_G := radon_open_measurable radon_V open_G.
pose eta' x := if pselect (G x) then eta x else eta0 x.
have eta'E x : G x -> eta' x = eta x by rewrite /eta'; case: pselect.
have eta'E0 x : ~ G x -> eta' x = eta0 x by rewrite /eta'; case: pselect.
have bound' x : N (eta' x) <= 1.
  by case: (pselect (G x))=> [Gx|nGx]; [rewrite eta'E | rewrite eta'E0].
have measurable' v : is_measure_measurable_function (dV V) (rt (fun x : X => dot v (eta' x))).
  have -> : (fun x : X => dot v (eta' x)) =
      (fun x => if pselect (G x) then dot v (eta x) else dot v (eta0 x)).
    by apply: funext=> x; rewrite /eta'; case: pselect.
  apply/(slice_rt_measurableP measure_mu).
  apply: (local_piecewise_measurable (f := fun x : X => (dot v (eta x) : S))
    (g := fun x : X => (dot v (eta0 x) : S)) measure_mu measurable_G).
  - exact/(slice_rt_measurableP (measure_restrict_is_measure measure_mu G)).
  - exact/(slice_rt_measurableP measure_mu).
have rep' g Dg : is_first_variation_test_field setT g Dg ->
    is_measure_integral (dV V) (rt (fun x : X => dot (g x) (eta' x)))
      (first_variation V Dg)%:E.
  move=> test_g.
  have [Cs [core_Cs mono_Cs exhaust_Cs]] := slice_compact_exhaustion open_G.
  have cutoff j : exists (phi : X -> R) (Dh : E -> Hom E E),
      [/\ forall x, Cs j x -> phi x = 1, forall x, ~ G x -> phi x = 0,
        forall x, 0 <= phi x <= 1,
        is_first_variation_test_field setT (fun x => phi x *: g x) Dh &
        spt (fun x => phi x *: g x) `<=` G].
    have [compact_C C_G] := core_Cs j.
    have [chi [Dchi [H [K [M [[_ [C_H one_H]] [compact_K [K_G off_K]] [_ range_chi]
        [class_chi diff_chi] _]]]]]] :=
      @allard_radial_smooth_localisation R n G (Cs j) open_G compact_C C_G.
    exists chi, (fun x => scalar_vector_product_linear_term (chi x) (g x) (Dchi x) (Dg x)).
    split=> //.
    - by move=> x Cx; exact: one_H (C_H x Cx).
    - by move=> x nGx; apply: (off_K x _).1=> Kx; exact: nGx (K_G x Kx).
    - exact: test_field_product class_chi diff_chi test_g.
    - have closed_K : closed K := compact_closed (@metric_hausdorff R X) compact_K.
      have sub : [set y : X | chi y *: g y <> 0] `<=` K.
        move=> y hy; apply: contrapT=> nKy; apply: hy.
        by rewrite (off_K y nKy).1 scale0r.
      by move=> x hx; apply: K_G; have := closureS sub hx; rewrite -((closure_id K).1 closed_K).
  have /choice [phi cut] := cutoff.
  have /choice [Dh hDh] := cut.
  pose F j x := dot (g x) (eta0 x) +
    (dot (phi j x *: g x) (eta x) - dot (phi j x *: g x) (eta0 x)).
  have integral_F j : is_measure_integral (dV V) (rt (F j)) (first_variation V Dg)%:E.
    have [_ _ _ test_j spt_j] := hDh j.
    have h := real_total_integral_add measure_mu (rep0 g Dg test_g)
      (real_total_integral_subtract measure_mu (rep _ _ test_j spt_j) (rep0 _ _ test_j)).
    by rewrite subrr addr0 in h.
  have summable_g : summable_real_functions (dV V) (fun x : X => N (g x)).
    by exists (radon_value (dV V) (fun x : X => N (g x)));
      exact: radon_value_integral measure_mu radon_V _ (test_field_norm_K test_g).
  have dot_bound (x : X) (e : E) : N e <= 1 -> `|dot (g x) e| <= N (g x).
    move=> Ne; apply: le_trans (inner_cauchy P (g x) e) _.
    by rewrite ler_piMr // inner_norm_nonnegative.
  pose G0 x := dot (g x) (eta' x).
  have control (x : X) : setT x -> (forall j, `|F j x| <= N (g x)) /\
      exists M, forall j, (M <= j)%N -> F j x = G0 x.
    move=> _; split.
      move=> j; have [_ _ range_j _ _] := hDh j.
      have /andP [phi0 phi1] := range_j x.
      have -> : F j x = (1 - phi j x) * dot (g x) (eta0 x) + phi j x * dot (g x) (eta x).
        have scaleE (c d : R) : c *: (d : R^o) = c * d by [].
        by rewrite /F !(bilZl (inner_bilinear P)) !scaleE; ring.
      apply: le_trans (ler_normD _ _) _.
      rewrite !normrM (ger0_norm phi0) ger0_norm ?subr_ge0 //.
      have := dot_bound x _ (bound0 x); have := dot_bound x _ (bound x).
      have := normr_ge0 (dot (g x) (eta x)); have := normr_ge0 (dot (g x) (eta0 x)).
      by nra.
    case: (pselect (G x))=> [Gx|nGx].
      have x_G : [set x] `<=` G by move=> y ->.
      have [j0 sub] := exhaust_Cs [set x] (@compact_set1 _ x) x_G.
      exists j0=> j j0j; have [one_j _ _ _ _] := hDh j.
      have Cx : Cs j x := mono_Cs _ _ j0j x (interior_subset (sub x erefl)).
      by rewrite /F /G0 (eta'E x Gx) (one_j x Cx) scale1r addrC subrK.
    exists 0%N=> j _; have [_ zero_j _ _ _] := hDh j.
    rewrite /F /G0 (eta'E0 x nGx) (zero_j x nGx) scale0r !(bil0l (inner_bilinear P)).
    by rewrite subrr addr0.
  have measurable_F j := (integral_F j).1.
  have [a [b [integral_a integral_b limit]]] := slice_dominated_limit measure_mu summable_g
    measurable_F (measure_almost_everywhere_true measure_mu) control.
  have aE j : a j = first_variation V Dg.
    by apply: EFin_inj; exact: measure_integral_unique (integral_a j) (integral_F j).
  have const : extended_order_limit (fun j => (a j)%:E) (first_variation V Dg)%:E.
    apply: real_error_extended_order_limit=> e positive_e; exists 0%N=> j _.
    by rewrite aE subrr normr0.
  by rewrite -(extended_order_limit_unique limit const).
have ae := allard_4_3_2_unique varifold_V radon_V bound' measurable' rep' bound0 measurable0
  rep0.
apply: (measure_null_subset measure_mu _ ae)=> x [Gx ne] /= same; apply: ne.
by move: same; rewrite (eta'E x Gx).
Qed.

(** Source for [allard_4_3_2_local_unique]: Allard 4.3, p. 435, the
    uniqueness of η(V; ·) up to ‖δV‖ null sets, for fields which represent
    δV by 4.3(2) only on the test fields with support in an open set G:
    two such fields agree at ‖δV‖ almost all points of G. Supporting lemma
    (localised uniqueness). *)
Theorem allard_4_3_2_local_unique (V : set GB -> \bar R) (G : set X) (eta1 eta2 : E -> E) :
  is_varifold V -> is_radon_measure (dV V) -> open G ->
  allard_open_polar_representation V G eta1 -> allard_open_polar_representation V G eta2 ->
  measure_almost_everywhere_on (dV V) G [set x | eta1 x = eta2 x].
Proof.
move=> varifold_V radon_V open_G rep1 rep2.
have measure_mu := total_first_variation_is_measure varifold_V.
have [eta0 [bound0 _ measurable0 rep0]] := allard_4_3_2 varifold_V radon_V.
have h1 := open_polar_representation_glue varifold_V radon_V open_G rep1 bound0
  measurable0 rep0.
have h2 := open_polar_representation_glue varifold_V radon_V open_G rep2 bound0
  measurable0 rep0.
rewrite !almost_everywhere_onE in h1 h2 *.
apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_and
  measure_mu h1 h2))=> x [e1 e2] Gx.
by rewrite /= e1 // e2.
Qed.

End LocalUniqueness.

Section OpenRepresentation.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation S := (real_line_metric R).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation rt := real_total_integrand.
Local Notation dV V := (total_first_variation V).
Local Notation spt g := (closure [set y : X | g y <> 0]).
Variable W : set X.
Local Notation GW := (@metric_subset R GB (pi @^-1` W)).
Local Notation ambient V := (@allard_local_to_ambient R n k W V).
Local Notation variation V := (@allard_local_total_first_variation R n k W V).
Local Notation cut V C := (@allard_local_base_cut R n k W V C).

(** Source for [allard_local_polar_field]: Allard 4.3(2), p. 435, for a
    varifold V in the open set W: |η| ≤ 1, the scalar components of η are
    ‖δV‖ measurable, and δV(g) = ∫ g(x) • η(x) d‖δV‖ x for every test
    field g with compact support in W, where δV(g) = δ(V_D)(g) for a
    compact set D ⊆ W with spt g ⊆ interior D. This is the hypothesis on
    η of [allard_4_10_1_open]. Definition. *)
Definition allard_local_polar_field (V : set GW -> \bar R) (eta : E -> E) : Prop :=
  [/\ forall x, N (eta x) <= 1,
    forall v : E, is_measure_measurable_function (variation V)
      (rt (fun x : X => dot v (eta x))) &
    forall (D : set X) (g : E -> E) (Dg : E -> Hom E E), compact D -> D `<=` W ->
      is_first_variation_test_field setT g Dg -> spt g `<=` interior D ->
      is_measure_integral (variation V) (rt (fun x : X => dot (g x) (eta x)))
        (first_variation (cut V D) Dg)%:E].

(** Source for [local_variation_outside]: Allard 4.2, p. 435: ‖δV‖ is the
    supremum of the measures ‖δ(V_C)‖ ⌞ interior C over the compact sets
    C ⊆ W, so ‖δV‖(A) = 0 whenever A does not meet W. Supporting lemma. *)
Lemma local_variation_outside (V : set GW -> \bar R) (A : set X) :
  @allard_local_varifold R n k W V -> A `<=` ~` W -> variation V A = 0.
Proof.
move=> is_V A_W.
have measure_nu := allard_local_total_first_variation_is_measure is_V.
pose core (C : set X) := compact C /\ C `<=` W.
pose comp C := measure_restrict (total_first_variation (cut V C)) (interior C).
have spec : is_extended_real_supremum [set z | exists C, core C /\ z = comp C A]
    (variation V A).
  exact: measure_family_supremum_specification.
apply/eqP; rewrite eq_le (measure_nonnegative measure_nu) andbT.
apply: (extended_real_supremum_least spec)=> z [C [[compact_C C_W] ->]].
have is_cut := allard_local_base_cut_varifold is_V compact_C C_W.
rewrite /comp /measure_restrict.
have -> : interior C `&` A = set0.
  apply/seteqP; split=> x // [Cx Ax].
  exact: A_W x Ax (C_W x (interior_subset Cx)).
by rewrite (measure_empty (total_first_variation_is_measure is_cut)).
Qed.

(** Source for [local_exhaustion_loss]: if every compact subset of W lies
    in the interior of some C_j, then ‖δV‖ vanishes on the complement of
    the union of the interiors of the C_j ([local_variation_outside]).
    Supporting lemma. *)
Lemma local_exhaustion_loss (V : set GW -> \bar R) (Cs : nat -> set X) :
  @allard_local_varifold R n k W V ->
  (forall D, compact D -> D `<=` W -> exists j, D `<=` interior (Cs j)) ->
  variation V (setT `\` \bigcup_(j in setT) interior (Cs j)) = 0.
Proof.
move=> is_V exhaust_Cs; apply: local_variation_outside is_V _=> x [_ outside] Wx.
have x_W : [set x] `<=` W by move=> y ->.
have [j sub] := exhaust_Cs [set x] (@compact_set1 _ x) x_W.
by apply: outside; exists j=> //; exact: sub x erefl.
Qed.

(** Source for [local_polar_field_transfer]: Allard 4.2, p. 435: if a
    varifold W' in R^n agrees with V, and ‖δW'‖ with ‖δV‖, over an open set
    H ⊆ W, then a field with the property 4.3(2) for V has it on H for W'.
    Supporting lemma. *)
Lemma local_polar_field_transfer (V : set GW -> \bar R) (W' : set GB -> \bar R)
    (H : set X) (eta : E -> E) :
  @allard_local_varifold R n k W V -> is_varifold W' -> is_radon_measure (dV W') ->
  open H -> H `<=` W ->
  (forall A, A `<=` pi @^-1` H -> W' A = ambient V A) ->
  (forall A, A `<=` H -> dV W' A = variation V A) ->
  allard_local_polar_field V eta -> allard_open_polar_representation W' H eta.
Proof.
move=> is_V varifold_W' radon_W' open_H H_W same_W same_delta [bound measurable rep].
have measure_nu := allard_local_total_first_variation_is_measure is_V.
have measure_delta := total_first_variation_is_measure varifold_W'.
have restrictE : measure_restrict (dV W') H = measure_restrict (variation V) H.
  by apply: funext=> A; apply: same_delta=> x [].
split=> // [v|g Dg test_g spt_g].
  by rewrite restrictE; exact: (measurable_function_for_restricted_measure measure_nu).
have [Cs [core_Cs _ exhaust_Cs]] := slice_compact_exhaustion open_H.
have [j spt_j] := exhaust_Cs _ (test_field_support_compact test_g) spt_g.
have [compact_C C_H] := core_Cs j.
have C_W := subset_trans C_H H_W.
have integral := rep _ _ _ compact_C C_W test_g spt_j.
have agree A : A `<=` pi @^-1` interior (Cs j) -> cut V (Cs j) A = W' A.
  move=> A_C; rewrite allard_local_base_cut_agreement; last first.
    by move=> z /A_C; exact: interior_subset.
  by rewrite same_W // => z /A_C /interior_subset /C_H.
rewrite -(slice_first_variation_locality (allard_local_base_cut_varifold is_V compact_C C_W)
  varifold_W' (@open_interior _ (Cs j)) agree test_g spt_j).
have off_H x : ~ H x -> dot (g x) (eta x) = 0.
  move=> nHx; rewrite (test_field_zero_off_support
    (fun h => nHx (C_H x (interior_subset (spt_j x h))))).
  exact: (bil0l (inner_bilinear P)).
apply/(allard_local_integral_agreement measure_delta measure_nu
  (radon_open_measurable radon_W' open_H) (slice_local_variation_measurable is_V open_H)
  same_delta off_H).
exact: integral.
Qed.

(** Source for [allard_4_3_2_open_unique]: Allard 4.3, p. 435, for a
    varifold V in the open set W: two fields with the property 4.3(2) agree
    at ‖δV‖ almost all points. Over the interior of each member C_j of an
    exhaustion of W the two fields represent the first variation of the
    localised varifold of [allard_radial_local_varifold]
    ([local_polar_field_transfer]), so [allard_4_3_2_local_unique]
    applies. Direct formalisation. *)
Theorem allard_4_3_2_open_unique (V : set GW -> \bar R) (eta1 eta2 : E -> E) :
  open W -> @allard_local_varifold R n k W V ->
  (forall D : set X, compact D -> D `<=` W -> (variation V D < +oo)%E) ->
  allard_local_polar_field V eta1 -> allard_local_polar_field V eta2 ->
  measure_almost_everywhere (variation V) [set x | eta1 x = eta2 x].
Proof.
move=> open_W is_V finite_V field1 field2.
have measure_nu := allard_local_total_first_variation_is_measure is_V.
have [Cs [core_Cs _ exhaust_Cs]] := slice_compact_exhaustion open_W.
rewrite /measure_almost_everywhere -setTD.
apply: (measure_almost_on_countable_cover (F := fun j => interior (Cs j)) measure_nu
  (countableP [set: nat]) (local_exhaustion_loss is_V exhaust_Cs))=> j _.
have [compact_C C_W] := core_Cs j.
have [Z [H [varifold_Z radon_Z [open_H [C_H H_W]] same_Z [_ delta_Z]]]] :=
  @allard_radial_local_varifold R n k W V (Cs j) is_V open_W compact_C C_W finite_V.
have rep1 := local_polar_field_transfer is_V varifold_Z radon_Z open_H H_W same_Z delta_Z
  field1.
have rep2 := local_polar_field_transfer is_V varifold_Z radon_Z open_H H_W same_Z delta_Z
  field2.
have ae := allard_4_3_2_local_unique varifold_Z radon_Z open_H rep1 rep2.
rewrite /measure_almost_everywhere_on in ae *.
apply: (measure_null_subset measure_nu (B := H `\` [set x | eta1 x = eta2 x])).
  by move=> x [Cx ne]; split=> //; exact: C_H x (interior_subset Cx).
by rewrite -delta_Z // => x [].
Qed.

(** Source for [allard_4_3_2_open]: Allard 4.3(1)–(2), p. 435, for a
    varifold V in the open set W with ‖δV‖ finite on the compact subsets of
    W: there is a ‖δV‖ measurable field η with |η| ≤ 1, |η(x)| = 1 for
    ‖δV‖ almost all x, and δV(g) = ∫ g(x) • η(x) d‖δV‖ x for every test
    field g with compact support in W. Clause (1) is void since
    Tan(W, x) = R^n. Direct formalisation, with the proof route of the
    module header. *)
Theorem allard_4_3_2_open (V : set GW -> \bar R) :
  open W -> @allard_local_varifold R n k W V ->
  (forall D : set X, compact D -> D `<=` W -> (variation V D < +oo)%E) ->
  exists eta : E -> E, allard_local_polar_field V eta /\
    measure_almost_everywhere (variation V) [set x | N (eta x) = 1].
Proof.
move=> open_W is_V finite_V.
have measure_nu := allard_local_total_first_variation_is_measure is_V.
have [Cs [core_Cs mono_Cs exhaust_Cs]] := slice_compact_exhaustion open_W.
have local j : exists (Z : set GB -> \bar R) (H : set X) (e : E -> E),
    [/\ is_varifold Z, is_radon_measure (dV Z), open H /\ Cs j `<=` H /\ H `<=` W,
      (forall A, A `<=` pi @^-1` H -> Z A = ambient V A) /\
        (forall A, A `<=` H -> dV Z A = variation V A) &
      [/\ forall x, N (e x) <= 1,
        measure_almost_everywhere (dV Z) [set x | N (e x) = 1],
        forall v : E, is_measure_measurable_function (dV Z) (rt (fun x : X => dot v (e x))) &
        forall g Dg, is_first_variation_test_field setT g Dg ->
          is_measure_integral (dV Z) (rt (fun x : X => dot (g x) (e x)))
            (first_variation Z Dg)%:E]].
  have [compact_C C_W] := core_Cs j.
  have [Z [H [varifold_Z radon_Z H_prop same_Z [_ delta_Z]]]] :=
    @allard_radial_local_varifold R n k W V (Cs j) is_V open_W compact_C C_W finite_V.
  have [e e_prop] := allard_4_3_2 varifold_Z radon_Z.
  by exists Z, H, e; split.
have /choice [Z hZ] := local.
have /choice [H hH] := hZ.
have /choice [e he] := hH.
have pair i j : (i <= j)%N ->
    measure_almost_everywhere (variation V) [set x | interior (Cs i) x -> e i x = e j x].
  move=> ij.
  have [varifold_i radon_i [_ [C_i _]] [same_i delta_i] [bound_i _ meas_i rep_i]] := he i.
  have [varifold_j radon_j [_ [C_j _]] [same_j delta_j] [bound_j _ meas_j rep_j]] := he j.
  have open_G : open (interior (Cs i)) := @open_interior _ (Cs i).
  have G_i : interior (Cs i) `<=` H i := fun x Gx => C_i x (interior_subset Gx).
  have G_j : interior (Cs i) `<=` H j :=
    fun x Gx => C_j x (mono_Cs i j ij x (interior_subset Gx)).
  have rep_ii := open_polar_representation_global (interior (Cs i)) varifold_i bound_i
    meas_i rep_i.
  have rep_ij : allard_open_polar_representation (Z j) (interior (Cs i)) (e i).
    apply: (open_polar_representation_transfer varifold_i varifold_j radon_i radon_j open_G
      _ _ rep_ii).
    - move=> A A_G; rewrite same_i ?same_j //.
        by move=> z /A_G; exact: G_j.
      by move=> z /A_G; exact: G_i.
    - by move=> A A_G; rewrite delta_i ?delta_j //; [exact: subset_trans A_G G_j |
        exact: subset_trans A_G G_i].
  have rep_jj := open_polar_representation_global (interior (Cs i)) varifold_j bound_j
    meas_j rep_j.
  have ae := allard_4_3_2_local_unique varifold_j radon_j open_G rep_ij rep_jj.
  rewrite -almost_everywhere_onE /measure_almost_everywhere_on -delta_j //.
  by move=> x [Gx _]; exact: G_j.
pose Q := [set x | forall i j, (i <= j)%N -> interior (Cs i) x -> e i x = e j x].
have ae_Q : measure_almost_everywhere (variation V) Q.
  have h := measure_almost_everywhere_countable measure_nu (countableP [set: nat * nat])
    (P := fun ij : nat * nat =>
      [set x | (ij.1 <= ij.2)%N -> interior (Cs ij.1) x -> e ij.1 x = e ij.2 x]) _.
  apply: (measure_almost_everywhere_mono measure_nu _ (h _))=> [x hx i j ij|[i j] _].
    exact: (hx (i, j) Logic.I ij).
  case: (leqP i j)=> [ij|ji].
    apply: (measure_almost_everywhere_mono measure_nu _ (pair i j ij))=> x hx _.
    exact: hx.
  apply: (measure_almost_everywhere_mono measure_nu _
    (measure_almost_everywhere_true measure_nu))=> x _ ij.
  by [].
have least x : W x ->
    exists j, interior (Cs j) x /\ forall i, interior (Cs i) x -> (j <= i)%N.
  move=> Wx.
  have x_W : [set x] `<=` W by move=> y ->.
  have [j0 sub] := exhaust_Cs [set x] (@compact_set1 _ x) x_W.
  have ex : exists j, `[< interior (Cs j) x >] by exists j0; apply/asboolP; exact: sub x erefl.
  case: (ex_minnP ex)=> j /asboolP Cj min_j; exists j; split=> // i Ci.
  by apply: min_j; apply/asboolP.
pose m x := xget 0%N [set j | interior (Cs j) x /\ forall i, interior (Cs i) x -> (j <= i)%N].
have mP x : W x -> interior (Cs (m x)) x /\ forall i, interior (Cs i) x -> (m x <= i)%N.
  by move=> Wx; exact: (xgetPex 0%N (least x Wx)).
pose eta x := if pselect (W x) then e (m x) x else 0.
have etaE x j : Q x -> interior (Cs j) x -> eta x = e j x.
  move=> Qx Cjx.
  have Wx : W x := (core_Cs j).2 x (interior_subset Cjx).
  have [Cmx min_x] := mP x Wx.
  rewrite /eta; case: pselect=> /= [_|nWx]; last by exfalso; exact: nWx Wx.
  exact: Qx _ _ (min_x j Cjx) Cmx.
have eta0 x : ~ W x -> eta x = 0 by rewrite /eta; case: pselect.
have bound x : N (eta x) <= 1.
  rewrite /eta; case: pselect=> /= [_|_]; first by have [_ _ _ _ []] := he (m x).
  by rewrite (inner_norm0 P).
have measurable v : is_measure_measurable_function (variation V)
    (rt (fun x : X => dot v (eta x))).
  pose F J x := if pselect (interior (Cs J) x) then dot v (e J x) else 0.
  apply: (slice_limit_measurable (F := F) measure_nu _ ae_Q).
    move=> J; apply/(slice_rt_measurableP measure_nu).
    have [varifold_J _ [_ [C_J _]] [_ delta_J] [_ _ meas_J _]] := he J.
    have restrictE : measure_restrict (variation V) (interior (Cs J)) =
        measure_restrict (dV (Z J)) (interior (Cs J)).
      apply: funext=> A; rewrite /measure_restrict delta_J // => x [Cx _].
      exact: C_J x (interior_subset Cx).
    apply: (local_piecewise_measurable (f := fun x : X => (dot v (e J x) : S))
      (g := fun _ : X => (0 : S)) measure_nu
      (slice_local_variation_measurable is_V (@open_interior _ (Cs J)))).
      rewrite restrictE; apply/(slice_rt_measurableP (measure_restrict_is_measure
        (total_first_variation_is_measure varifold_J) _)).
      exact: (measurable_function_for_restricted_measure
        (total_first_variation_is_measure varifold_J)).
    exact: measurable_total_constant.
  move=> x Qx; case: (pselect (W x))=> [Wx|nWx].
    have x_W : [set x] `<=` W by move=> y ->.
    have [J0 sub] := exhaust_Cs [set x] (@compact_set1 _ x) x_W.
    exists J0=> J J0J.
    have CJx : interior (Cs J) x by apply: (interiorS (mono_Cs _ _ J0J)); exact: sub x erefl.
    by rewrite /F; case: pselect=> /= // _; rewrite (etaE x J Qx CJx).
  exists 0%N=> J _; rewrite /F (eta0 x nWx) (bil0r (inner_bilinear P)).
  case: pselect=> // CJx; exfalso.
  exact: nWx ((core_Cs J).2 x (interior_subset CJx)).
have unit : measure_almost_everywhere (variation V) [set x | N (eta x) = 1].
  rewrite /measure_almost_everywhere -setTD.
  apply: (measure_almost_on_countable_cover (F := fun j => interior (Cs j)) measure_nu
    (countableP [set: nat]) (local_exhaustion_loss is_V exhaust_Cs))=> j _.
  rewrite almost_everywhere_onE.
  have [varifold_j _ [_ [C_j _]] [_ delta_j] [_ unit_j _ _]] := he j.
  have unit_j' : measure_almost_everywhere (variation V)
      [set x | interior (Cs j) x -> N (e j x) = 1].
    rewrite -almost_everywhere_onE /measure_almost_everywhere_on -delta_j; last first.
      by move=> x [Cx _]; exact: C_j x (interior_subset Cx).
    apply: (measure_null_subset (total_first_variation_is_measure varifold_j) _ unit_j).
    by move=> x [_ nx].
  apply: (measure_almost_everywhere_mono measure_nu _
    (measure_almost_everywhere_and measure_nu ae_Q unit_j'))=> x [Qx ux] Cx /=.
  by rewrite (etaE x j Qx Cx) ux.
exists eta; split=> //; split=> // D g Dg compact_D D_W test_g spt_g.
have [j D_j] := exhaust_Cs D compact_D D_W.
have [varifold_j radon_j [open_H [C_H H_W]] [same_j delta_j] [_ _ _ rep_j]] := he j.
have spt_j : spt g `<=` interior (Cs j) :=
  subset_trans spt_g (subset_trans (@interior_subset _ D) D_j).
have agree A : A `<=` pi @^-1` interior D -> cut V D A = Z j A.
  move=> A_D; rewrite allard_local_base_cut_agreement; last first.
    by move=> z /A_D; exact: interior_subset.
  rewrite same_j // => z /A_D /interior_subset /D_j /interior_subset.
  exact: C_H.
rewrite (slice_first_variation_locality (allard_local_base_cut_varifold is_V compact_D D_W)
  varifold_j (@open_interior _ D) agree test_g spt_g).
have off_H x : ~ H j x -> dot (g x) (e j x) = 0.
  move=> nHx; rewrite (test_field_zero_off_support
    (fun h => nHx (C_H x (interior_subset (spt_j x h))))).
  exact: (bil0l (inner_bilinear P)).
have integral_j := (allard_local_integral_agreement
  (total_first_variation_is_measure varifold_j) measure_nu
  (radon_open_measurable radon_j open_H) (slice_local_variation_measurable is_V open_H)
  delta_j off_H _).1 (rep_j g Dg test_g).
apply: (slice_almost_integral measure_nu ae_Q _ integral_j)=> x Qx.
case: (pselect (interior (Cs j) x))=> [Cx|nCx]; first by rewrite (etaE x j Qx Cx).
rewrite (test_field_zero_off_support (fun h => nCx (spt_j x h))).
by rewrite !(bil0l (inner_bilinear P)).
Qed.

(** Source for [allard_local_eta]: Allard 4.3, p. 435: the function
    η(V; ·), chosen among the fields of [allard_4_3_2_open] (0 when there
    is none). Definition. *)
Definition allard_local_eta (V : set GW -> \bar R) : E -> E :=
  match pselect (exists eta : E -> E, allard_local_polar_field V eta /\
    measure_almost_everywhere (variation V) [set x | N (eta x) = 1]) with
  | left h => projT1 (cid h)
  | right _ => fun=> 0
  end.

(** Source for [allard_local_etaP]: Allard 4.3(1)–(2), p. 435: the
    function η(V; ·) has the properties of [allard_4_3_2_open]. Direct
    formalisation. *)
Theorem allard_local_etaP (V : set GW -> \bar R) :
  open W -> @allard_local_varifold R n k W V ->
  (forall D : set X, compact D -> D `<=` W -> (variation V D < +oo)%E) ->
  allard_local_polar_field V (allard_local_eta V) /\
    measure_almost_everywhere (variation V) [set x | N (allard_local_eta V x) = 1].
Proof.
move=> open_W is_V finite_V; rewrite /allard_local_eta.
case: pselect=> [h|none]; first exact: (projT2 (cid h)).
by exfalso; apply: none; exact: allard_4_3_2_open.
Qed.

End OpenRepresentation.
