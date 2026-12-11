(** Federer (1969), 4.2.26, p. 431. The common
    degree-zero translation uses the exact total masses
    of the ordinary and modular variations. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentMassSealed IntegralCurrentClassesUP
  IntegralCurrentInclusions RadonMeasureUP MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic
  EuclideanLebesgueDimensions ExtendedRealOrderLimit
  CubicalRetraction CubicalRetractionSymmetry CubicalRetractionIntegralSimplex
  AdmissibleDeformationUP DeformationTheoremTranslation FlatChainsModNuMass
  FlatChainsModNuBoundaryApprox NuDeformationTranslationIntegral
  NuDeformationTranslationVariation NuDeformationPairedTranslationAdmissible
  NuDeformationWeightedConvergenceCurrent NuDeformationUnitMassZero.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitZeroTranslation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable K : smooth_compact_set hNX Full.
Variable nu : nat.
Local Notation C := (@current_space R h2 n Full hFull 0%N).
Local Notation M := (@CurrentMass.value R h2 n 0%N Full hFull).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu 0%N).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation Cube := (@cubical_unit_cube R n).
Variable T : C.
Hypothesis hT : @is_integral_flat_current R h2 n Full hFull 0%N T.
Hypothesis hM : (Mnu T < +oo)%E.
Variable Y : nat -> C.
Hypothesis hY : @nu_approximating_sequence R h2 n Full hFull nu K 0%N T Y.
Local Notation hR i := (integral_current_normal_supported (hY.1 i)).1.1.1.
Local Notation var i := (@deformation_variation R h2 n 0%N (Y (i)%N) (hR
  (i)%N)).
Local Notation mu := (@nu_deformation_variation R h2 n nu 0%N T).
Local Notation deg a P := (@is_admissible_degree_current R h2 n
  (fun x : X => @cubical_retraction_weight R n 0%N (x + a)) 0%N P).

(** Source for [nu_deformation_unit_zero_translation]:
    the degree-zero part of 4.2.9, p. 408 as extended in
    Federer 4.2.26, p. 431. Almost every translation has
    finite weights for the original countable sequence
    and the modular variation. All finite degree-zero
    weights are exact totals. *)
Lemma nu_deformation_unit_zero_translation (N : set E) :
  Leb N = 0%E -> exists a,
    ~ N a /\ Cube a /\ (forall i, deg a (Y i)) /\
    (W mu 0%N a < +oo)%E /\
    extended_order_limit (fun i => W (var i) 0%N a) (W mu 0%N a) /\
    extended_order_limit (fun i => M (Y i)) (Mnu T).
Proof.
move=> hN.
have [hMu [hRad eMu]] := @nu_deformation_variation_laws R h2 n nu 0%N T hT hM.
have hMuFin : (mu setT < +oo)%E by rewrite eMu.
have hWMu := @nu_deformation_weighted_integral_finite_almost R n 0%N
  mu (leq0n _) hMu hRad hMuFin.
pose hWMu' := (measure_almost_everywhere_on_implication _ _ _).1 hWMu.
have hOrd i : is_measure (var i) /\ is_radon_measure (var i) /\ (var i setT <
  +oo)%E.
  have [hm hr _ hFin] := @nu_deformation_integral_variation_laws R h2 n K
    0%N (Y i) (hY.1 i).
  by split=> //.
have hWP i := @nu_deformation_weighted_integral_finite_almost R n 0%N
  (var i) (leq0n _) (hOrd i).1 (hOrd i).2.1 (hOrd i).2.2.
have hDeg i := @nu_deformation_integral_natural_degree_almost
  R h2 n K 0%N (Y i) (leq0n _) (hY.1 i).
pose P i := [set a | Cube a -> deg a (Y i) /\ (W (var i) 0%N a < +oo)%E].
have hPi i : measure_almost_everywhere Leb (P i).
  have hD := (measure_almost_everywhere_on_implication _ _ _).1 (hDeg i).
  have hW := (measure_almost_everywhere_on_implication _ _ _).1 (hWP i).
  have hBoth := measure_almost_everywhere_and hLeb hD hW.
  apply: (measure_almost_everywhere_mono hLeb _ hBoth)=> a [h1 h2'] ha.
  exact: (conj (h1 ha) (h2' ha)).
have hAll := measure_almost_everywhere_countable hLeb (countableP (@setT nat))
  (fun i _ => hPi i).
pose Good := [set a | (W mu 0%N a < +oo)%E /\
  forall i, deg a (Y i) /\ (W (var i) 0%N a < +oo)%E].
have hGood : measure_almost_everywhere_on Leb Cube Good.
  apply/measure_almost_everywhere_on_implication.
  have hBoth := measure_almost_everywhere_and hLeb hWMu' hAll.
  apply: (measure_almost_everywhere_mono hLeb _ hBoth)=> a [h1 h2'] ha.
  by split; [exact: h1 | move=> i; exact: (h2' i I ha)].
have hBad := @measure_null_union R E Leb hLeb N (Cube `\` Good) hN hGood.
have hCubePos : (0 < Leb Cube)%E.
  by rewrite (@cubical_unit_cube_measure R n) lte_fin ltr0n expn_gt0.
have [a [ha hAvoid]] := @deformation_good_point R n Cube _ hCubePos hBad.
have hNa : ~ N a by move=> h; apply: hAvoid; left.
have [hW hAU] : Good a by apply: contrapT=> h; apply: hAvoid; right.
have hLim := @nu_deformation_ordinary_variations_total_limit R h2 n nu
  0%N K T Y (fun i => hR i) hT hY hM.
have eR : (fun i => W (var i) 0%N a) = (fun i => var i setT).
  apply: funext=> i.
  exact: (@nu_deformation_weighted_degree_zero R n (var i) a
    (hOrd i).1 (hOrd i).2.1 (hAU i).2).
have hWL : extended_order_limit (fun i => W (var i) 0%N a) (W mu 0%N a).
  by rewrite eR (@nu_deformation_weighted_degree_zero R n mu a hMu hRad hW).
have eOrd : (fun i => var i setT) = (fun i => M (Y i)).
  by apply: funext=> i; exact: deformation_variation_total.
exists a; split=> //; split=> //; split; first by move=> i; exact: (hAU i).1.
split=> //; split=> //.
by rewrite eOrd eMu in hLim.
Qed.
End NuDeformationUnitZeroTranslation.
