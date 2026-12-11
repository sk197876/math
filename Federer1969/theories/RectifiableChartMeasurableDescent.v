(** Federer (1969), 4.1.30, p. 388:
    measurability passes from the compact injective
    parameter charts of 3.2.18 to their
    original Hausdorff-measured carrier. The proof uses
    the preceding measurable-image theorem, 3.2.5,
    and sends every parameter exception through
    the actual Lipschitz chart before recombination. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MeasureSplit
  GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric LipschitzUP LipschitzBasic HausdorffMeasure
  HausdorffLipschitzImages EuclideanLebesgueDimensions
  EuclideanHausdorffLebesgue LipschitzMeasurableImages
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureFiniteClosure MeasureCountableClosure MeasurableFunctionUP
  MeasurableAlmostModification BorelRegularMeasureUP TopologicalBorel
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  RectifiableCompactChartsUP RectifiableCompactChartLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [rectifiable_chart_measurable_descent]: the
    countable compact-chart reduction in the proof
    of 4.1.30, p. 388. The
    ambient Hausdorff measure need not be sigma
    finite. The partial function keeps its actual
    domain; only its conull domain is assumed,
    as required in 2.3.2, p. 73. *)
Theorem rectifiable_chart_measurable_descent (R:realType) m n
    (lambda:R) (W:set (R_n R n))
    (C:nat->set (R_n R m))
    (psi:nat->R_n R m->R_n R n)
    (Z:topologicalType) (zero:Z)
    (q:partial_function (R_n R n) Z)
    (p:nat->partial_function (R_n R m) Z):
  @is_rectifiable_compact_chart_cover R m n lambda W C psi->
  measure_measurable (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) W->
  measure_almost_everywhere (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (partial_function_domain q)->
  (forall y,~W y->partial_function_graph q y zero)->
  (forall i,is_measure_measurable_function (@euclidean_lebesgue_measure R m) (p i))->
  (forall i,measure_almost_everywhere_on (@euclidean_lebesgue_measure R m)
    (C i) (partial_function_agreement
      (partial_function_precompose (psi i) q) (p i)))->
  is_measure_measurable_function (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) q.
Proof.
move=>hCover hW hDomain hOutside hP hAgreement.
pose X:=inner_metric_space (@euclidean_inner_productP R m).
pose Y:=inner_metric_space (@euclidean_inner_productP R n).
pose L:=@euclidean_lebesgue_measure R m.
pose hL:=euclidean_lebesgue_is_measure R m.
pose H:=@hausdorff_measure R Y m.
pose hH:=@hausdorff_measure_is_measure R Y m.
pose Good i:=partial_function_agreement
  (partial_function_precompose (psi i) q) (p i).
pose Bad i:=psi i @` (C i `\` Good i).
pose N:=(W `\` (\bigcup_i psi i @` C i)) `|` (\bigcup_i Bad i).
have hBad i:H (Bad i)=0.
  have hEstimate:=@hausdorff_lipschitz_image_bound R X Y
    (psi i) lambda m (rectifiable_chart_global_bound (hCover.1 i).1)
    (C i `\` Good i).
  rewrite (euclidean_hausdorff_spherical_lebesgue _).1
    (hAgreement i) mule0 in hEstimate.
  apply/eqP;by rewrite eq_le hEstimate (measure_nonnegative hH).
have hN:H N=0.
  apply: (@measure_null_union R Y H hH _ _ hCover.2.2).
  apply:(@measure_null_countable_union R Y nat H hH setT Bad (countableP _)).
  by move=>i _;exact:hBad i.
constructor;first exact:hDomain.
move=>O hO.
pose A i:=psi i @` (C i `&` partial_function_preimage (p i) O).
pose Outside:=[set y|~W y /\ O zero].
pose S:=(\bigcup_i A i) `|` Outside.
have hAMeas i:measure_measurable H (A i).
  apply:euclidean_lipschitz_measurable_image.
  - exact:metric_lipschitz_of_bound (rectifiable_chart_global_bound (hCover.1 i).1).
  - apply: (@measure_measurable_intersection R X L hL).
    + apply:(borel_regular_borel_measurable hL (euclidean_lebesgue_borel_regular R m)).
      exact:closed_borel_set (compact_closed (@metric_hausdorff R X)
        (rectifiable_chart_compact (hCover.1 i).1)).
    + exact: (@measurable_function_open_preimage R X Z L (p i) (hP i) O hO).
have hOutsideMeas:measure_measurable H Outside.
  case:(pselect (O zero))=>hZero.
  - have hSame:Outside=~` W.
      apply/seteqP;split=>y;first by move=>[].
      by move=>hy;split.
    rewrite hSame;exact:measure_measurable_complement hW.
  - have hSame:Outside=set0.
      apply/seteqP;split=>y;last by move=>[].
      by move=>[_ hz];exact:hZero hz.
    rewrite hSame;exact:measure_measurable_empty hH.
have hS:measure_measurable H S.
  apply: (@measure_measurable_union R Y H hH); last exact: hOutsideMeas.
  apply:(@measure_measurable_countable_union R Y nat H hH setT A (countableP _)).
  by move=>i _;exact:hAMeas i.
apply:(@measurable_set_null_modification R Y H hH S
  (partial_function_preimage q O) N hN _ hS)=>y hNotN.
have hAway i a:C i a->psi i a=y->Good i a.
  move=>hA hValue;apply:contrapT=>hBadA.
  apply:hNotN;right;exists i;first exact Logic.I.
  exists a;last exact:hValue.
  by split.
split.
- move=>[[i _ [a [hA [z [hValue hOZ]]] hPoint]]|[hNotW hOZero]].
  + have[r [hQ hPi]]:=hAway i a hA hPoint.
    have hSame:r=z:=partial_function_single_valued hPi hValue.
    exists z;split;last exact:hOZ.
    rewrite -hPoint -hSame;exact:hQ.
  + exists zero;split;last exact:hOZero.
    exact:hOutside y hNotW.
- move=>[z [hValue hOZ]].
  case:(pselect (W y))=>hWY;last first.
  + right;split;first exact:hWY.
    have hSame:zero=z:=partial_function_single_valued (hOutside y hWY) hValue.
    by rewrite hSame.
  + have hInCover:(\bigcup_i psi i @` C i) y.
      apply:contrapT=>hNotCover;apply:hNotN;left;by split.
    have[i _ [a hA hPoint]]:=hInCover.
    have[r [hQ hPi]]:=hAway i a hA hPoint.
    have hQY:partial_function_graph q y r by rewrite -hPoint.
    have hSame:r=z:=partial_function_single_valued hQY hValue.
    left;exists i;first exact Logic.I.
    exists a;last exact:hPoint.
    split;first exact:hA.
    exists z;split;last exact:hOZ.
    by rewrite -hSame.
Qed.
