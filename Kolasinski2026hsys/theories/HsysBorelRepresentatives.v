(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.1 (mr:stress): "We fix Borel functions u : U -> R^{n+1} and
    Du : U -> Hom(R^n, R^{n+1}) representing u and its weak derivative."

    The statement of 4.7 ([hsys_theorem_4_7_statement], HsysWeakSolution.v)
    concerns arbitrary maps u and Du forming a weak solution in the sense
    of 2.4. This file supplies the representatives of 3.1: Borel maps ū
    and Dū with ū = u and Dū = Du at L^n almost all points of U, which
    again form a weak solution; and it shows that the hypothesis of 4.7 on
    the distortion and its conclusion (u ∈ L^∞(U(0, ρ), R^{n+1})) do not
    depend on the representatives.

    Sources: Federer 2.3.6, p. 77 (Borel representatives, first corollary
    of Lusin's theorem, [lusin_borel_version_metric]), 2.3.2(7), p. 73,
    and 3.1.4, p. 214 (measurability through coordinates), 2.4.9 and
    2.4.12, pp. 85–87 (null modifications), Gilbarg and Trudinger (7.16),
    p. 149 (weak derivatives are defined by integrals, which ignore null
    sets). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric HomInner LinearBasis
  FiniteDualDimension EuclideanBallVolume InnerNormedTopology MeasureSplit
  EuclideanHomInnerCharts EuclideanCoordinateHom EuclideanCoordinateTopology
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  NormDifferentialUP Distributions SymmetricMultiIndices
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasurableFunctionUP
  MeasurableAlmostModification CountablyMeasurableUP CountablyMeasurableBasic
  CountablyMeasurableNullModification MeasureIntegralUP
  MeasureIntegralAlmostEquality RestrictedIntegralIdentity
  SummableRealFunctionUP MeasureLpNormAlmostEquality
  MeasureEssentialNormComparison MeasureExponentDomain TotalScalarLpUP
  TotalScalarMeasurability FiniteCoordinateMeasurability
  FiniteNormMetricPolish EuclideanHorizontalDimension
  BorelRegularMeasureUP BorelFunctionUP BorelFunctionBasic TopologicalBorel
  LusinBorelVersion MeasurableTotalBasic MeasurableTotalRealAddition.
From GT2001 Require Import WeakDerivative SobolevVectorMaps
  SobolevChainRuleTools PotentialMorreyMollification.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysPushSetting.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NullModification.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.

(** Source for [hsys_lp_almost_equal]: Federer 2.4.12, pp. 86–87, and
    2.5.7, p. 98: if f ∈ L^p(μ) and g = f μ almost everywhere, then
    g ∈ L^p(μ) (measurability is kept under null modifications, Federer
    2.3.2, and the norm is unchanged). *)
Lemma hsys_lp_almost_equal (p : \bar R) (f g : X -> R) :
  total_scalar_lp mu p f -> measure_almost_everywhere mu [set x | f x = g x] ->
  total_scalar_lp mu p g.
Proof.
move=> [hp [hf [hn hc]]] he.
have heq : measure_almost_equal mu (total_scalar_function f)
    (total_scalar_function g).
  apply: (measure_almost_everywhere_mono hm _ he) => x hx.
  by exists (f x); split=> //; rewrite /= hx.
have hg := measurable_function_almost_equal hm hf heq.
split=> //; split=> //; split.
  suff <- : total_scalar_lp_norm mu p f = total_scalar_lp_norm mu p g by [].
  case: p hp hn hc => [p| |] hp hn hc //.
  - have hp1 : (1 <= p)%R by move: hp; rewrite lee_fin.
    exact: (@measure_lp_norm_almost_equal R X R^o (fun y : R => `|y|%R)
      (scalar_absolute_value_norm R) mu hm p _ _ hp1 hf hg heq).
  - exact: (@measure_essential_norm_almost_equal R X R mu hm
      (fun y : R => `|y|%R) _ _ heq).
apply: (countably_measurable_function_almost_equal hm _ hc hg heq).
have hH := @metric_hausdorff R
  (real_norm_metric_space (scalar_absolute_value_norm R)).
exact: (accessible_closed_set1 (hausdorff_accessible hH)).
Qed.

End NullModification.

Section WeakDerivativeNullModification.
Variables (R : realType) (n i : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hMeas : measure_measurable Leb U.
Local Notation mu := (measure_restrict Leb U).
Local Notation hmu := (measure_restrict_is_measure hLeb U).

(** Source for [hsys_locally_integrable_almost_equal]: Gilbarg and
    Trudinger, §7.3, p. 149, with Federer 2.3.2 and 2.4.9, p. 85: local
    integrability on U is kept when the function is changed on an
    L^n null subset of U. *)
Lemma hsys_locally_integrable_almost_equal (f g : X -> R) :
  @locally_integrable R n U f ->
  measure_almost_everywhere_on Leb U [set x | f x = g x] ->
  @locally_integrable R n U g.
Proof.
move=> [hf hloc] he.
have he' : measure_almost_everywhere mu [set x | f x = g x] by [].
split.
  apply: (measurable_function_almost_equal hmu hf).
  apply: (measure_almost_everywhere_mono hmu _ he') => x hx.
  by exists (f x : real_line_metric R); split=> //; rewrite /= hx.
move=> K hK hKU; have [a ha] := hloc K hK hKU.
have hmK := measure_restrict_is_measure hLeb (K : set T).
exists a; apply: (measure_integral_almost_equal hmK ha).
have heK : measure_restrict Leb (K : set T) (~` [set x | f x = g x]) = 0.
  apply: (measure_null_subset hLeb _ he) => x [hx hn]; split=> //.
  exact: hKU.
apply: (measure_almost_everywhere_mono hmK _ heK) => x hx.
by exists (f x)%:E; rewrite !real_total_integrand_graph hx.
Qed.

(** Source for [hsys_weak_derivative_almost_equal]: Gilbarg and
    Trudinger (7.16), p. 149: the defining identity involves only
    integrals over U, which are unchanged when u and v are changed on
    null sets (Federer 2.4.9, p. 85). If v is a weak derivative of u, u'
    = u and v' = v at L^n almost all points of U, then v' is a weak
    derivative of u'. *)
Lemma hsys_weak_derivative_almost_equal (a : symmetric_indices n i)
    (u v u' v' : X -> R) :
  @has_weak_derivative R n U hU i a u v ->
  measure_almost_everywhere_on Leb U [set x | u x = u' x] ->
  measure_almost_everywhere_on Leb U [set x | v x = v' x] ->
  @has_weak_derivative R n U hU i a u' v'.
Proof.
move=> [hu hv hTest] heu hev.
split; [exact: hsys_locally_integrable_almost_equal hu heu |
  exact: hsys_locally_integrable_almost_equal hv hev | ].
move=> theta; have [b [hb hb']] := hTest theta.
exists b; split.
  have h1 := (@restricted_integral_zero_extension_iff R XT Leb hLeb U _ _
    hMeas).2 hb.
  apply: (@restricted_integral_zero_extension_iff R XT Leb hLeb U _ _
    hMeas).1.
  apply: (measure_integral_almost_equal hmu h1).
  apply: (measure_almost_everywhere_mono hmu _ heu) => x hx.
  by eexists; rewrite !real_total_integrand_graph -hx.
have h2 := (@restricted_integral_zero_extension_iff R XT Leb hLeb U _ _
  hMeas).2 hb'.
apply: (@restricted_integral_zero_extension_iff R XT Leb hLeb U _ _ hMeas).1.
apply: (measure_integral_almost_equal hmu h2).
apply: (measure_almost_everywhere_mono hmu _ hev) => x hx.
by eexists; rewrite !real_total_integrand_graph -hx.
Qed.

End WeakDerivativeNullModification.

Section VectorNullModification.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hMeas : measure_measurable Leb U.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hmu := (measure_restrict_is_measure hLeb (U : set T)).

(** Source for [hsys_vector_sobolev_almost_equal]: Gilbarg and
    Trudinger, §7.5, p. 153, applied to the coordinates (Kolasiński
    (2026), 2.4): if u ∈ W^{1,p}(U, R^m) with weak differential Du, and
    u' = u, Du' = Du at L^n almost all points of U, then
    u' ∈ W^{1,p}(U, R^m) with weak differential Du'. *)
Lemma hsys_vector_sobolev_almost_equal (p : R) (u u' : X -> R_n R m)
    (Du Du' : X -> Hom X (R_n R m)) :
  is_vector_sobolev_map hU p u Du ->
  measure_almost_everywhere_on Leb U [set x | u x = u' x] ->
  measure_almost_everywhere_on Leb U [set x | Du x = Du' x] ->
  is_vector_sobolev_map hU p u' Du'.
Proof.
move=> [hD hLp] heu heD.
have hj (j : 'I_m) : measure_almost_everywhere_on Leb U
    [set x | vector_coordinate_function u j x =
      vector_coordinate_function u' j x].
  apply: (measure_null_subset hLeb _ heu) => x [hx hn]; split=> //.
  by move=> e; apply: hn; rewrite /= /vector_coordinate_function e.
have hij (i : 'I_n) (j : 'I_m) : measure_almost_everywhere_on Leb U
    [set x | vector_weak_partial Du i j x = vector_weak_partial Du' i j x].
  apply: (measure_null_subset hLeb _ heD) => x [hx hn]; split=> //.
  by move=> e; apply: hn; rewrite /= /vector_weak_partial e.
split.
  move=> i j; exact: (hsys_weak_derivative_almost_equal hMeas (hD i j)).
move=> j; split.
  exact: (hsys_lp_almost_equal hmu (hLp j).1 (hj j)).
move=> i; exact: (hsys_lp_almost_equal hmu ((hLp j).2 i) (hij i j)).
Qed.

End VectorNullModification.

Section BorelRepresentatives.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation ex := (@coordinate_basis R n).
Local Notation ez := (@coordinate_basis R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation BH := (hom_inner_productP hX hZ heX).
Local Notation hNH := (inner_norm_real_norm BH).
Local Notation HXZ := (real_norm_metric_space hNH).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation U := (hsys_ball 0 1).
Local Notation hU := (@gt_ball_norm_domain_interior R n 0 1).
Local Notation lam := (measure_restrict Leb (U : set T)).
Local Notation hlam := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation dotZ := (@euclidean_inner_product R n.+1).

(** Source for [hsys_ball_measurable]: the open ball U(c, r) is L^n
    measurable (Federer 2.2.3 and 2.8.1); GT2001
    [gt_ball_lebesgue_measurable]. *)
Lemma hsys_ball_measurable (c : X) (r : R) :
  measure_measurable Leb (hsys_ball c r : set T).
Proof. exact: (@gt_ball_lebesgue_measurable R n c r). Qed.

(** Source for [hsys_weak_solution_almost_equal]: Kolasiński (2026),
    3.1 and 2.4: the property of being a weak solution of the H-system
    does not depend on the representatives of u and Du; both integrals of
    2.4(1) are integrals over U, unchanged under null modifications of the
    integrands (Federer 2.4.9, p. 85), and W^{1,n}(U, R^{n+1}) is
    preserved by [hsys_vector_sobolev_almost_equal]. *)
Lemma hsys_weak_solution_almost_equal (h : R) (H : Z -> R)
    (u u' : X -> Z) (Du Du' : X -> Hom X Z) :
  hsys_weak_solution h H u Du ->
  measure_almost_everywhere_on Leb U [set x | u x = u' x] ->
  measure_almost_everywhere_on Leb U [set x | Du x = Du' x] ->
  hsys_weak_solution h H u' Du'.
Proof.
move=> [hH [hS hE]] heu heD; split=> //; split.
  exact: (hsys_vector_sobolev_almost_equal (hsys_ball_measurable 0 1) hS
    heu heD).
move=> psi Dpsi hpsi hb; have [a [ha1 ha2]] := hE psi Dpsi hpsi hb.
have heu' : measure_almost_everywhere lam [set x | u x = u' x] by [].
have heD' : measure_almost_everywhere lam [set x | Du x = Du' x] by [].
exists a; split.
  apply: (measure_integral_almost_equal hlam ha1).
  apply: (measure_almost_everywhere_mono hlam _ heD') => x hx.
  by eexists; rewrite !real_total_integrand_graph -hx.
apply: (measure_integral_almost_equal hlam ha2).
apply: (measure_almost_everywhere_mono hlam _
  (measure_almost_everywhere_and hlam heu' heD')) => x [hx1 hx2].
by eexists; rewrite !real_total_integrand_graph /hsys_map_J -hx1 -hx2.
Qed.

(** Source for [hsys_entry_hom]: the linear map h |-> h_i e_j of
    Hom(R^n, R^{n+1}) (Federer 1.4.5, p. 21, the maps
    x |-> e_k*(x) v_i). Supporting definition. *)
Definition hsys_entry_hom (i : 'I_n) (j : 'I_n.+1) : Hom X Z :=
  coordinate_hom (fun k : 'I_n => if k == i then ez j else 0).

(** Source for [hsys_entry_homE]: (h |-> h_i e_j)(h) = h_i e_j. *)
Lemma hsys_entry_homE i j (h : X) : hsys_entry_hom i j h = h i *: ez j.
Proof.
rewrite /hsys_entry_hom coordinate_homE (bigD1 i) //= eqxx big1 ?addr0 //.
by move=> k /negbTE ->; rewrite scaler0.
Qed.

(** Source for [hsys_hom_entry_expansion]: A = Σ_i Σ_j A(e_i)_j
    (h |-> h_i e_j) for A ∈ Hom(R^n, R^{n+1}), Federer 1.4.5, p. 21. *)
Lemma hsys_hom_entry_expansion (A : Hom X Z) :
  A = \sum_i \sum_j A (ex i) j *: hsys_entry_hom i j.
Proof.
apply: hom_ext => h.
have hev (F : 'I_n -> Hom X Z) : (\sum_i F i) h = \sum_i F i h.
  exact: (big_morph (fun f : Hom X Z => f h) (fun f g => hom_addE f g h)
    (@hom_zeroE R X Z h) _ _ _).
have hev' (F : 'I_n.+1 -> Hom X Z) : (\sum_j F j) h = \sum_j F j h.
  exact: (big_morph (fun f : Hom X Z => f h) (fun f g => hom_addE f g h)
    (@hom_zeroE R X Z h) _ _ _).
rewrite hev -{1}(euclidean_coordinate_expansion h) linear_sum.
apply: eq_bigr => i _; rewrite hev' linearZ.
transitivity (h i *: \sum_j A (ex i) j *: ez j).
  by rewrite euclidean_coordinate_expansion.
rewrite scaler_sumr; apply: eq_bigr => j _.
by rewrite hom_scaleE hsys_entry_homE !scalerA mulrC.
Qed.

(** Source for [hsys_hom_functional_expansion]: a linear functional
    ℓ on Hom(R^n, R^{n+1}) satisfies ℓ(A) = Σ_i Σ_j A(e_i)_j ℓ(h |-> h_i
    e_j), Federer 1.4.5, p. 21. *)
Lemma hsys_hom_functional_expansion (l : Hom (Hom X Z) R^o) (A : Hom X Z) :
  l A = \sum_i \sum_j A (ex i) j * l (hsys_entry_hom i j).
Proof.
rewrite {1}(hsys_hom_entry_expansion A) linear_sum.
apply: eq_bigr => i _; rewrite linear_sum; apply: eq_bigr => j _.
by rewrite linearZ.
Qed.

(** Source for [hsys_scale_measurable]: Federer 2.3.2(2), p. 73: if a is
    μ measurable, so is [x |-> a(x) c]. Supporting lemma. *)
Lemma hsys_scale_measurable (mu : set T -> \bar R) (hm : is_measure mu)
    (a : X -> R) (c : R) :
  is_measure_measurable_function mu
    (partial_function_total (a : T -> real_line_metric R)) ->
  is_measure_measurable_function mu
    (partial_function_total ((fun x => a x * c) : T -> real_line_metric R)).
Proof.
move=> ha.
apply: (measurable_total_borel_postcomposition hm (g := fun y :
  real_line_metric R => (y * c : real_line_metric R)) ha).
by apply: continuous_borel_function; exact: mulrr_continuous.
Qed.

(** Source for [hsys_hom_measurable]: Federer 2.3.2(7), p. 73, and
    3.1.4, p. 214 ([finite_coordinate_field_measurable]): a map into
    Hom(R^n, R^{n+1}) is μ measurable if its entries Du(x)(e_i)_j are;
    every coordinate functional of a basis of Hom(R^n, R^{n+1}) is a
    linear combination of the entries ([hsys_hom_functional_expansion]). *)
Lemma hsys_hom_measurable (mu : set T -> \bar R) (hm : is_measure mu)
    (Du : X -> Hom X Z) :
  (forall i j, is_measure_measurable_function mu
    (partial_function_total
      ((fun x => Du x (ex i) j) : T -> real_line_metric R))) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (Du x : HXZ))).
Proof.
move=> hD; have [b hb] := @euclidean_hom_ordinal_basis_exists R n n.+1.
apply: (@finite_coordinate_field_measurable R T (Hom X Z) _ hNH _ b hb mu hm
  Du) => k.
have e : (fun x => ((dual_basis hb k (Du x) : R) : real_line_metric R)) =
    (fun x => \sum_i \sum_j Du x (ex i) j * dual_basis hb k
      (hsys_entry_hom i j)).
  by apply: funext => x; rewrite hsys_hom_functional_expansion.
rewrite e; apply: (gt_7_5_sum_measurable hm) => i.
apply: (gt_7_5_sum_measurable hm) => j.
exact: hsys_scale_measurable.
Qed.

(** Source for [hsys_ball_lebesgue_finite]: L^n(U(c, r)) = α(n) r^n < ∞,
    Federer 2.7.16, p. 135 ([euclidean_ball_measure]). *)
Lemma hsys_ball_lebesgue (c : X) (r : R) : 0 < r ->
  Leb (hsys_ball c r : set T) = (euclidean_unit_ball_volume R n * r ^+ n)%:E.
Proof.
move=> hr.
have e : (hsys_ball c r : set T) = [set y : T | `|y - c| < r].
  by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
by rewrite e; exact: euclidean_ball_measure.
Qed.

(** Source for [hsys_borel_representatives]: Kolasiński (2026), 3.1:
    if u is a weak solution of the H-system with weak differential Du,
    there are Borel maps ū : R^n -> R^{n+1} and
    Dū : R^n -> Hom(R^n, R^{n+1}) with ū = u and Dū = Du at L^n almost
    all points of U; they again form a weak solution. The Borel maps come
    from Federer 2.3.6, p. 77 ([lusin_borel_version_metric]), applied to
    L^n ⌞ U, which is Borel regular and finite, and to the L^n ⌞ U
    measurable maps u and Du (measurable through their coordinates,
    Federer 2.3.2(7), 3.1.4). *)
Theorem hsys_borel_representatives (h : R) (H : Z -> R) (u : X -> Z)
    (Du : X -> Hom X Z) :
  hsys_weak_solution h H u Du ->
  exists (ub : X -> Z) (Dub : X -> Hom X Z),
  [/\ is_borel_function (ub : T -> TZ), is_borel_function (Dub : T -> HXZ),
    measure_almost_everywhere_on Leb U [set x | u x = ub x],
    measure_almost_everywhere_on Leb U [set x | Du x = Dub x] &
    hsys_weak_solution h H ub Dub].
Proof.
move=> hW; have [hH [[hD hLp] hE]] := hW.
have hbr : is_borel_regular_measure lam := hsys_lam_borel_regular n 1.
have hcount : measure_countably_measurable lam setT.
  apply: finite_measurable_set_countably_measurable.
    exact: measure_measurable_whole hlam.
  by rewrite /measure_restrict setIT hsys_ball_lebesgue ?ltr01 // ltry.
have hum : is_measure_measurable_function lam
    (partial_function_total (fun x => (u x : NTZ))).
  apply: (gt_7_5_vector_measurable hlam) => j.
  exact: (total_scalar_real_measurable hlam (hLp j).1.2.1).
have hDm : is_measure_measurable_function lam
    (partial_function_total (fun x => (Du x : HXZ))).
  apply: (hsys_hom_measurable hlam) => i j.
  exact: (total_scalar_real_measurable hlam ((hLp j).2 i).2.1).
have [D [hDc hDd]] :=
  finite_norm_metric_separable hNZ (@coordinate_basisP R n.+1).
have [ub0 [hub0 hau]] := @lusin_borel_version_metric R T NTZ lam hlam hbr D
  _ 0 hDc hDd hum hcount.
have [b hb] := @euclidean_hom_ordinal_basis_exists R n n.+1.
have [E [hEc hEd]] := finite_norm_metric_separable hNH hb.
have [Dub [hDub haD]] := @lusin_borel_version_metric R T HXZ lam hlam hbr E
  _ 0 hEc hEd hDm hcount.
rewrite /measure_almost_equal partial_function_total_agreement in hau.
rewrite /measure_almost_equal partial_function_total_agreement in haD.
exists ub0, Dub; split=> //.
exact: (hsys_weak_solution_almost_equal hW hau haD).
Qed.

(** Source for [hsys_ae_eq_sym]: the relation "f = g at L^n almost all
    points of A" is symmetric, Federer 2.3.1, p. 72. *)
Lemma hsys_ae_eq_sym (Y : Type) (A : set T) (f g : X -> Y) :
  measure_almost_everywhere_on Leb A [set x | f x = g x] ->
  measure_almost_everywhere_on Leb A [set x | g x = f x].
Proof.
move=> h; apply: (measure_null_subset hLeb _ h) => x [hx hn].
by split=> // e; apply: hn; rewrite /= e.
Qed.

(** Source for [hsys_distortion_almost_equal]: Kolasiński (2026), 4.7,
    the hypothesis |Du(x)|^n <= κ |J u(x)| for L^n almost all x ∈ U
    with |u(x)| > R_0 does not depend on the representatives of u and
    Du (Federer 2.3.1, p. 72: null sets). *)
Lemma hsys_distortion_almost_equal (R0 kappa : R) (u u' : X -> Z)
    (Du Du' : X -> Hom X Z) :
  measure_almost_everywhere_on Leb U [set x | u x = u' x] ->
  measure_almost_everywhere_on Leb U [set x | Du x = Du' x] ->
  measure_almost_everywhere_on Leb (U `&` [set x | R0 < NZ (u x)])
    [set x | hsys_hom_norm (Du x) ^+ n <= kappa * NZ (hsys_map_J Du x)] ->
  measure_almost_everywhere_on Leb (U `&` [set x | R0 < NZ (u' x)])
    [set x | hsys_hom_norm (Du' x) ^+ n <= kappa * NZ (hsys_map_J Du' x)].
Proof.
move=> heu heD hk.
apply: (measure_null_subset hLeb _ (measure_null_union hLeb
  (measure_null_union hLeb hk heu) heD)).
move=> x [[hx hR] hn].
have [e1|e1] := pselect (u x = u' x); last by left; right.
have [e2|e2] := pselect (Du x = Du' x); last by right.
left; left; split; first by split=> //=; rewrite e1.
by move=> hP; apply: hn; rewrite /= /hsys_map_J -e2.
Qed.

(** Source for [hsys_essentially_bounded_almost_equal]: Kolasiński
    (2026), 4.7, the conclusion u ∈ L^∞(U(0, ρ), R^{n+1}) does not depend
    on the representative of u: if A ⊆ U and u' = u at L^n almost all
    points of U, then |u'| is bounded at L^n almost all points of A
    whenever |u| is. *)
Lemma hsys_essentially_bounded_almost_equal (A : set T) (u u' : X -> Z) :
  A `<=` U -> measure_almost_everywhere_on Leb U [set x | u x = u' x] ->
  hsys_essentially_bounded A u -> hsys_essentially_bounded A u'.
Proof.
move=> hA heu [C hC]; exists C.
apply: (measure_null_subset hLeb _ (measure_null_union hLeb hC heu)).
move=> x [hx hn].
have [e1|e1] := pselect (u x = u' x); last by right; split=> //; exact: hA.
by left; split=> // hP; apply: hn; rewrite /= -e1.
Qed.

(** Source for [hsys_ball_sub]: U(0, ρ) ⊆ U(0, ρ') for ρ <= ρ'. *)
Lemma hsys_ball_sub (rho rho' : R) : rho <= rho' ->
  (hsys_ball 0 rho : set T) `<=` hsys_ball 0 rho'.
Proof. by move=> hr x hx; exact: lt_le_trans hx hr. Qed.

(** Source for [hsys_4_7_of_borel]: Kolasiński (2026), 3.1 and 4.7: it
    suffices to prove 4.7 for Borel representatives u, Du (fixed in
    3.1); the general statement [hsys_theorem_4_7_statement] follows by
    [hsys_borel_representatives], [hsys_distortion_almost_equal] and
    [hsys_essentially_bounded_almost_equal]. *)
Theorem hsys_4_7_of_borel :
  (forall (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z)
      (R0 kappa : R),
    (2 <= n)%N -> 0 <= h -> hsys_weak_solution h H u Du ->
    is_borel_function (u : T -> TZ) -> is_borel_function (Du : T -> HXZ) ->
    0 <= R0 -> Num.sqrt (n%:R) ^+ n <= kappa ->
    measure_almost_everywhere_on Leb (U `&` [set x | R0 < NZ (u x)])
      [set x | hsys_hom_norm (Du x) ^+ n <= kappa * NZ (hsys_map_J Du x)] ->
    forall rho : R, 0 < rho < 1 ->
      hsys_essentially_bounded (hsys_ball 0 rho) u) ->
  @hsys_theorem_4_7_statement R n.
Proof.
move=> hB h H u Du R0 kappa hn hh hW hR0 hk hd rho hrho.
have [ub [Dub [hub hDub heu heD hWb]]] := hsys_borel_representatives hW.
have hdb := hsys_distortion_almost_equal heu heD hd.
have hb := hB h H ub Dub R0 kappa hn hh hWb hub hDub hR0 hk hdb rho hrho.
have /andP[_ hr1] := hrho.
exact: (hsys_essentially_bounded_almost_equal (hsys_ball_sub (ltW hr1))
  (hsys_ae_eq_sym heu) hb).
Qed.

End BorelRepresentatives.
