(** Federer (1969), 4.1.28, p. 386,
    implication (5) to (4): the
    positive finite density locus has
    a finite-Hausdorff rectifiable carrier.
    Reuse the original countable rectifiable
    Borel enlargement and 2.10.19(1),(3),
    p. 181. The auxiliary one-half
    threshold contains every positive integer
    density and introduces no final hypothesis. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology lra.
From Federer Require Import CountableOrderIntervals
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction MeasureAbsoluteContinuity MeasureNullModification
  BorelRegularMeasureUP RegularMeasureUP TopologicalBorel BorelFamilyBasic
  BorelFunctionUP ExtendedRealOrderTopology MetricDensities MetricUpperDensityBorel
  HausdorffMeasure FiniteUpperDensityHausdorffBound
  RectifiableSetUP RectifiableElementary CountablyRectifiableBorelEnlargement
  FiniteUpperMetricDensityAbsoluteContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [finite_density_rectifiable_carrier]: the
    finite measurable carrier needed in
    (5) implies (4) of 4.1.28,
    p. 386. Its Hausdorff measure
    is derived from the original density
    lower bound. Neither a finite
    Hausdorff measure of U nor an
    additional measure representation is assumed. *)
Theorem finite_density_rectifiable_carrier (R : realType) (X : metricType R) m
    (mu : set X -> \bar R) (E K : set X) :
  let H := @hausdorff_measure R X m in
  is_measure mu -> is_borel_regular_measure mu -> mu setT < +oo ->
  is_measure_m_rectifiable mu m E -> borel_set E ->
  measure_almost_everywhere mu E -> closed K -> measure_almost_everywhere mu K ->
  measure_almost_everywhere mu [set x |
    ((1/2)%R%:E < upper_metric_density m mu x < +oo)%E] ->
  exists B : set X, borel_set B /\ B `<=` (K `&` E) /\
    is_measure_m_rectifiable H m B /\ measure_almost_everywhere mu B /\
    is_absolutely_continuous_measure mu H /\
    forall A, measure_restrict H B A <= (2 : R)%:E*mu A.
Proof.
move=> H hMu hRegular hFinite hRect hEBorel hEAlmost hKClosed hKAlmost hDensity.
have hH := @hausdorff_measure_is_measure R X m.
have [[_ [S [hS hLoss]]] _] := hRect.
have [F [hSF [hFBorel hFRect]]] := countably_rectifiable_borel_enlargement hS.
have hSImp : measure_almost_everywhere mu [set x | E x -> S x].
  exact: (measure_almost_everywhere_on_implication mu E S).1 hLoss.
have hSAlmost : measure_almost_everywhere mu S.
  apply: (measure_almost_everywhere_mono hMu _
    (measure_almost_everywhere_and hMu hEAlmost hSImp)) => x [hx hAt].
  exact: hAt hx.
have hFAlmost : measure_almost_everywhere mu F.
  exact (@measure_almost_everywhere_mono R X mu hMu S F hSF hSAlmost).
pose Good := [set x | ((1/2)%R%:E < upper_metric_density m mu x < +oo)%E].
pose B := [set x | F x /\ E x /\ K x /\ Good x].
have hInter (S1 S2 : set X) (h1 : borel_set S1) (h2 : borel_set S2) :
    borel_set (S1 `&` S2) :=
  @borel_family_binary_intersection X setT (@borel_set X) (borel_sets_family X) S1 S2 h1 h2.
have hGoodBorel : borel_set Good.
  have hUpper := @metric_upper_density_borel R X m mu hMu.
  have hLowerSet : borel_set [set x | (1/2)%R%:E < upper_metric_density m mu x].
    exact: (hUpper [set z : extended_real_line R | (1/2)%R%:E < z]
      (@order_strict_upper_ray_open _
        [the orderTopologicalType _ of order_topology (\bar R)] (1/2)%R%:E)).
  have hFiniteSet : borel_set [set x | upper_metric_density m mu x < +oo].
    exact: (hUpper [set z : extended_real_line R | z < +oo]
      (@order_strict_lower_ray_open _
        [the orderTopologicalType _ of order_topology (\bar R)] +oo)).
  have hEqual : Good = [set x | (1/2)%R%:E < upper_metric_density m mu x] `&`
      [set x | upper_metric_density m mu x < +oo].
    apply: funext => x; apply: propext; split.
    - by move=> /andP[hLower hUpperFinite]; split.
    - move=> [hLower hUpperFinite]; by apply/andP; split.
  rewrite hEqual. exact (@hInter _ _ hLowerSet hFiniteSet).
have hBBorel : borel_set B.
  exact (@hInter F _ hFBorel (@hInter E _ hEBorel
    (@hInter K Good (closed_borel_set hKClosed) hGoodBorel))).
have hBAlmost : measure_almost_everywhere mu B.
  have hKG := @measure_almost_everywhere_and R X mu hMu K Good hKAlmost hDensity.
  have hEKG := @measure_almost_everywhere_and R X mu hMu E (K `&` Good) hEAlmost hKG.
  exact (@measure_almost_everywhere_and R X mu hMu F (E `&` (K `&` Good)) hFAlmost hEKG).
pose t : R := (1/2)%R.
have hT : (0 < t)%R by rewrite /t; lra.
have hInverse : (t^-1 = 2)%R by rewrite /t div1r invrK.
have hLower x : B x -> t%:E < upper_metric_density m mu x.
  move=> [_ [_ [_ hAt]]]; exact: (andP hAt).1.
have hComparison A : measure_restrict H B A <= (2 : R)%:E*mu A.
  have hBound := @finite_upper_density_hausdorff_bound R X m mu (B `&` A) t
    hMu hRegular hFinite hT (fun x hx => @hLower x hx.1).
  rewrite hInverse in hBound.
  apply: le_trans hBound _.
  apply: lee_wpmul2l; first by rewrite lee_fin ler0n.
  exact (@measure_mono R X mu hMu (B `&` A) A (fun x hx => hx.2)).
have hTotalNum : mu setT \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hMu setT)); exact: hFinite.
have hTotalValue : mu setT = (fine (mu setT))%:E by rewrite fineK.
have hHFinite : H B < +oo.
  have hBound := hComparison setT.
  rewrite /measure_restrict setIT hTotalValue -EFinM in hBound.
  exact: le_lt_trans hBound (ltry _).
have hBCountableRect : is_countably_m_rectifiable m B.
  exact (@countably_rectifiable_subset R X m F B (fun x hx => hx.1) hFRect).
have hHRect : is_measure_m_rectifiable H m B.
  split; last exact: hHFinite.
  split; first exact: hH.
  exists B; split; first exact: hBCountableRect.
  rewrite /measure_almost_included setDv; exact: (measure_empty hH).
have hFiniteDensity : measure_almost_everywhere mu [set x | upper_metric_density m mu x < +oo].
  apply: (measure_almost_everywhere_mono hMu _ hDensity) => x hx; exact: (andP hx).2.
have hAC := @finite_upper_metric_density_absolute_continuity R X m mu hMu
  (borel_regular_is_regular hMu hRegular) hFiniteDensity.
exists B; split; first exact: hBBorel.
split; first by move=> x [_ [hx [hK _]]]; split.
split; first exact: hHRect.
split; first exact: hBAlmost.
by split.
Qed.
