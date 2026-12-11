(** Federer (1969), 4.1.28, p. 386:
    disjoint compact injective charts reduce the
    original integer field to rectifiable chart
    currents in one compact neighbourhood. No extra
    normality, representation or bounded multiplicity is used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormBoundedLinearTopology InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps FiniteCoordinates ExteriorGrading
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry CurrentOpenRestriction
  SmoothCompactSet SmoothCompactNeighbourhoods FlatCurrentsUP
  CompactSummableMultivectors CompactSummableMultivectorDensity
  CurrentLipschitzLebesgueActionDensity CurrentFlatLipschitzPushforwardSealed
  LipschitzUP LipschitzBasic CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  CurrentRectifiableSourceUP RectifiableCompactChartsUP RectifiableCompactCharts
  RectifiableChartDensityUP RectifiableChartDensitySealed RectifiableChartImageLocal
  CharacteristicFunctionSealed MeasureUP MeasureIntegralUP SummableRealFunctionUP
  HausdorffMeasure ExteriorNorm MeasureAlmostUP RectifiableIntegerChartImage
  RectifiableCurrentApproximationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_integer_rectifiable_chart_currents_exists]: the
    original countable chart reduction of integer
    multiplicity in 4.1.28, p. 386. Each
    actual image is rectifiable in one common
    compact neighbourhood; its literal source action
    and exact support bound are retained. *)
Theorem current_integer_rectifiable_chart_currents_exists (R:realType)
    (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m):
  @is_current_rectifiable_field R h2 n m U K xi->
  measure_almost_everywhere_on (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (current_rectifiable_field_locus xi)
    [set y | exists q : nat, exterior_norm (euclidean_two_nonzero R)
      (@euclidean_inner_productP R n) (xi y)=q%:R]->
  exists C:nat->set (R_n R m),
  exists f:nat->R_n R m->R_n R n,
  exists L:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U,
  exists P:nat->@current_space R h2 n U hU m,
    @is_rectifiable_compact_chart_cover R m n 2%R
      (current_rectifiable_field_locus xi) C f /\
    (forall i,@is_rectifiable_current_supported_in R h2 n m U hU L (P i)) /\
    (forall i,@is_current_rectifiable_source R h2 n m U hU
      (fun y=>@CharacteristicFunction.value R (R_n R n) (f i @` C i) y*:xi y) (P i)) /\
    forall i,@current_support R h2 n U hU m (P i) `<=` f i @` C i.
Proof.
move=>hXi hInteger.
pose X:=R_n R m.
pose Y:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R m).
pose NY:=inner_norm (@euclidean_inner_productP R n).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R m).
pose hNY:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose FullX:=fun _ : X=>True.
pose FullY:=fun _ : Y=>True.
pose hFullX:=fun (x:X) (_:True)=>norm_full_domain_interior NX x.
pose hFullY:=fun (y:Y) (_:True)=>norm_full_domain_interior NY y.
pose W:=current_rectifiable_field_locus xi.
have hTwo:1<(2:R) by rewrite ltr1n.
have[C [f hCover]]:=@federer_3_2_18 R m n 2%R W
  (current_rectifiable_field_rectifiable hXi)
  (@current_rectifiable_locus_measurable R h2 n m U K xi hXi) hTwo.
have[L hKL]:=@smooth_compact_neighbourhood_exists R Y NY hNY n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU K.
have[b hIntegral]:=current_rectifiable_field_summable hXi.
pose zeta i:=@RectifiableChartDensity.value R h2 m n 2%R U K xi (C i) (f i) b
  hTwo hXi (hCover.1 i).1 (hCover.1 i).2 hIntegral.
have hZeta i:=@RectifiableChartDensity.laws R h2 m n 2%R U K xi (C i) (f i) b
  hTwo hXi (hCover.1 i).1 (hCover.1 i).2 hIntegral.
pose input i:=@compact_summable_multivector_current R h2 m m FullX hFullX (zeta i).
pose hInput i:=@current_lipschitz_lebesgue_action_density_flat R h2 m m FullX hFullX (zeta i).
pose hLip i:=metric_lipschitz_of_bound (rectifiable_chart_global_bound (hCover.1 i).1).
pose hLocal i:=@metric_lipschitz_is_local R (real_norm_metric_space hNX)
  (real_norm_metric_space hNY) setT (f i) (hLip i).
pose hImage:=fun (x:X) (_:True)=>Logic.I.
pose Q i:=@CurrentFlatLipschitzPushforward.value R h2 m n m FullX FullY hFullX hFullY
  (f i) hImage (hLocal i) (input i) (hInput i).
pose hUFull:=fun (y:Y) (_:U y)=>Logic.I.
pose P i:=@current_open_restriction R h2 n m U FullY hU hFullY hUFull (Q i).
have hImageK i:f i @` C i `<=` smooth_compact_carrier K.
  move=>y hy;exact:(@current_rectifiable_locus_in_compact R h2 n m U K xi hXi)
    y ((hCover.1 i).2 y hy).
have hImageU i:f i @` C i `<=` U.
  move=>y hy;exact:smooth_compact_in_domain K y (hImageK i y hy).
have hNeighbourhood i:forall y,(f i @` C i) y->
    @nbhs _ (real_norm_metric_space hNY) y (smooth_compact_carrier L).
  move=>y hy.
  exact:(@norm_domain_interior_neighbourhood R Y NY hNY (smooth_compact_carrier L) y).1
    (@hKL y (hImageK i y hy)).
have hPieces i:=@rectifiable_chart_image_original_open R h2 m n 2%R W (C i) (f i)
  xi b (zeta i) (hCover.1 i).1 (hZeta i) U hU (hImageU i) L (hNeighbourhood i).
have hRect i:=@rectifiable_integer_chart_image_original_open R h2 m n 2%R W (C i) (f i)
  xi b (zeta i) (hCover.1 i).1 (hZeta i) (hCover.1 i).2 hInteger U hU L (hNeighbourhood i).
exists C,f,L,P;split;first exact:hCover.
split;first by move=>i;exact:hRect.
split;first by move=>i;exact:(hPieces i).2.1.
by move=>i;exact:(hPieces i).2.2.
Qed.
