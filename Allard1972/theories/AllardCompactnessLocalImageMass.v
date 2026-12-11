(** Allard (1972), end of the proof of 6.3, p. 458.
    The fibre weights in the projection estimate are the
    original densities of the integral varifold. Cut its
    series on the good centres, and read the original
    density from a compact neighbourhood of those centres. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MetricSubsetBackground Hom NormDifferentialUP LipschitzUP EuclideanLinearJacobian HausdorffMeasure
  HausdorffClosedCoverAgreement
  RectifiableSetUP MeasureRectifiableSubset MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  RadonMeasureUP MeasureDensity TopologicalBorel BorelRegularMeasureUP NonnegativeSum
  NonnegativeSumSupport MetricDensities PartialFunctionUP SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardLocalVarifolds AllardSetVarifold AllardRectifiableSum AllardRectifiableDensity
  AllardCompactnessStatement AllardLocalIntegralCut AllardLocalWeightRegularity
  AllardLocalVarifoldRestriction AllardRadialSmoothLocalisation AllardCompactnessProjectionMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessLocalImageMass.
Variables (R : realType) (k n m : nat).
Local Notation IP t := (@euclidean_inner_productP R t).
Local Notation X := (inner_metric_space (IP n)).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation HX := (@hausdorff_measure R X k).
Local Notation HY := (@hausdorff_measure R Y k).
Variable U : set X.
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n k U V).
Local Notation cut C := (@allard_local_base_cut R n k U V C).
Variables (K A : set X) (D : set Y) (L : Hom (R_n R n) (R_n R m)).
Variable theta : X -> nat.
Local Notation J := (fun z : GB => euclidean_linear_jacobian k (hom_comp L (set_val z.2))).
Local Notation fibre y := (A `&` [set x : X | L x = y]).

Theorem allard_6_3_local_image_mass_bound (b : R) :
  (k <= n)%N -> open U -> is_local_integral_varifold V -> compact K -> K `<=` U ->
  borel_set A -> A `<=` interior K -> is_varifold (cut A) ->
  (forall x, A x -> partial_function_graph (metric_density k mu) x ((theta x)%:R)%:E) ->
  norm_bounded_linear (inner_norm (IP n)) (inner_norm (IP m)) L ->
  is_metric_lipschitz setT (L : X -> Y) ->
  (forall x, A x -> D (L x)) -> measure_measurable HY D ->
  0 <= b -> (forall y, (nonnegative_sum (fibre y) (fun x => ((theta x)%:R : R)%:E) <= b%:E)%E) ->
  (measure_with_density (cut A) (real_total_integrand J) setT <= b%:E * HY D)%E.
Proof.
move=> dimension open_U [is_V [c [E [c_pos E_U meas_E rect_E series]]]] compact_K K_U
  borel_A A_int varifold_A density_theta bounded_L lip_L image_D meas_D b0 bound.
have measure_H := @hausdorff_measure_is_measure R X k.
have regular_H := @hausdorff_measure_borel_regular R X k.
have measurable A' : borel_set A' -> measure_measurable HX A'.
  exact: (borel_regular_borel_measurable measure_H regular_H).
have [chi [Dchi [H [K' [M0 [[open_H [K_H one_H]] [compact_K' [K'_U off_K']] _ _ _]]]]]] :=
  @allard_radial_smooth_localisation R n U K open_U compact_K K_U.
have H_K' : H `<=` K'.
  move=> x Hx; apply: contrapT=> outside.
  by have := (off_K' x outside).1; rewrite (one_H x Hx)=> /eqP; rewrite oner_eq0.
have K_int : K `<=` interior K'.
  by move=> x Kx; exact: (filterS H_K' (open_nbhs_nbhs (conj open_H (K_H x Kx)))).
have meas_K : measure_measurable HX K.
  exact: measurable K (closed_borel_set (compact_closed (@metric_hausdorff R X) compact_K)).
have [rect_K meas_EK series_K] := @allard_local_base_cut_integral_series R n k U V K K' c E
  compact_K' K'_U K_int meas_K E_U meas_E rect_E series.
have [rect_A meas_EA series_A] := @allard_local_base_cut_integral_series R n k U V A K c E
  compact_K K_U A_int (measurable A borel_A) E_U meas_E rect_E series.
pose E_K i := E i `&` K.
pose E_A i := E i `&` A.
pose coeff i : R := (c i)%:R.
pose W i := @set_varifold R n k (E_K i).
have coeff0 i : 0 < coeff i by rewrite /coeff ltr0n c_pos.
have locrect_K i : @is_locally_rectifiable_set R n k (E_K i).
  split; first exact: meas_EK.
  move=> F _; apply: measure_rectifiable_subset (rect_K i).
  by move=> x [].
have series_weight := @rectifiable_varifold_weight R n k (cut K) coeff E_K W locrect_K
  (fun i => set_varifold_set_varifold (locrect_K i)) series_K.
have radon_K := (allard_3_1 (allard_local_base_cut_varifold is_V compact_K K_U)).2.
have fin F : compact F -> (@rectifiable_sum_measure R n k coeff E_K F < +oo)%E.
  by move=> compact_F; rewrite -series_weight; exact: (@radon_compact_finite R X _ radon_K F compact_F).
have density_K := @rectifiable_sum_density_ae R n k coeff E_K coeff0 locrect_K fin.
rewrite -series_weight in density_K.
have cut_agrees F : F `<=` interior K -> varifold_weight (cut K) F = mu F.
  move=> subset_F; rewrite allard_local_base_cut_weight.
  by rewrite (setIidl (subset_trans subset_F (@interior_subset X K))).
have weights_agree : measure_almost_everywhere_on HX A [set x |
    rectifiable_sum_density coeff E_A x = ((theta x)%:R : R)%:E].
  apply: (measure_null_subset measure_H _ density_K)=> x [Ax disagree]; split; first exact: I.
  move=> at_x; apply: disagree.
  have local_x := (@allard_density_local_agreement R X k (varifold_weight (cut K)) mu
    (interior K) x (open_interior K) (A_int x Ax) cut_agrees _).1 at_x.
  have equal := partial_function_single_valued local_x (density_theta x Ax).
  change (rectifiable_sum_density coeff E_A x = ((theta x)%:R : R)%:E).
  rewrite -equal /rectifiable_sum_density.
  apply: nonnegative_sum_ext=> i _; case: (pselect (E i x))=> Ex.
  - by rewrite (asboolT (conj Ex Ax)) (asboolT (conj Ex (interior_subset (A_int x Ax)))).
  - have hA : ~ E_A i x by move=> [Eix _]; exact: Ex Eix.
    have hK : ~ E_K i x by move=> [Eix _]; exact: Ex Eix.
    by rewrite (asboolF hA) (asboolF hK).
apply: (@allard_6_3_image_mass_bound R k n m (cut A) L A D E_A coeff
  (fun x => ((theta x)%:R : R)%:E) b dimension varifold_A coeff0 _ series_A bounded_L lip_L
  _ image_D meas_D weights_agree b0 bound).
- by move=> i; split; [exact: rect_A | exact: meas_EA].
- by move=> i x [].
Qed.

End CompactnessLocalImageMass.
