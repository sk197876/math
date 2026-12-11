(** Federer (1969), 4.1.28, p. 385, proof
    of (3) to (2): every original oriented
    rectangular parallelepiped is a finite integral
    sum of original simplexes, by 4.1.11,
    p. 366. Apply the exact same-box decomposition
    retained in 4.1.23, p. 380, before any
    Lipschitz image or approximation is taken. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import CurrentLipschitzCompactImage
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct FiniteExteriorPowers
  SmoothCompactSet CurrentSpaces CurrentOpenRestriction
  EuclideanLebesgueDimensions MeasureUP EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicCurrent EuclideanOpenCoordinateBoxUP
  EuclideanOpenBoxMeasurability CurrentCharacteristicDensity
  OrientedRectangleDomain ScalarSegmentFactors CurrentScalarRectangle
  CurrentScalarRectangleVertex ScalarRectangleEndpointSequence
  ScalarRectangleIntegralPolyhedral ScalarRectangleBoxDensity
  ClosedCoordinateBoxConvex ClosedCoordinateBoxGeometry
  EuclideanCompactLebesgueData
  CharacteristicCurrentAlgebra CharacteristicCurrentNullBoundary
  PolyhedralCurrentAlgebra PolyhedralOpenRestriction CurrentApproximationOpenRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [closed_coordinate_box_integral_current]:
    the literal top-degree coordinate-box current in
    the proof of 4.1.28, p. 385, is
    integral polyhedral with its full original closed
    box as compact index. All corners, factorial
    simplex terms and the dimension-zero cube are retained. *)
Theorem closed_coordinate_box_integral_current (R : realType)
    (h2 : (1+1:R)!=0) m (a b : R_n R m)
    (hStrict : forall i, a i<b i)
    (hMeas : measure_measurable (@euclidean_lebesgue_measure R m)
      (@closed_coordinate_box R m a b)) :
  @integral_polyhedral_current_class R h2 m m (fun _ => True)
    (fun x (_ : True) => norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) x)
    (@closed_coordinate_box_index R m a b)
    (@euclidean_characteristic_current R h2 m (@closed_coordinate_box R m a b) hMeas).
Proof.
pose f := @scalar_rectangle_endpoint_sequence R m a b.
have hDimension : oriented_rectangle_dimension (@scalar_segment_factors R f)=m.
  exact: (@scalar_rectangle_endpoint_sequence_dimension R m a b).
have hEntries : forall i : 'I_m, nth (0,0) f (val i)=(a i,b i).
  move=> i; exact: (@scalar_rectangle_endpoint_sequence_values R m a b i).
have hOrdered : @scalar_rectangle_ordered R f.
  exact: (@scalar_rectangle_endpoint_sequence_ordered R m a b hStrict).
clearbody f.
case: m /hDimension in a b hStrict hMeas hEntries *.
pose d := oriented_rectangle_dimension (@scalar_segment_factors R f).
pose X := R_n R d.
pose lower : X := [ffun i => (nth (0,0) f (val i)).1].
pose upper : X := [ffun i => (nth (0,0) f (val i)).2].
have hLower : lower=a.
  apply/ffunP=> i; rewrite /lower ffunE (@hEntries i); reflexivity.
have hUpper : upper=b.
  apply/ffunP=> i; rewrite /upper ffunE (@hEntries i); reflexivity.
have hCorners : forall x, @is_current_scalar_rectangle_vertex R f x ->
    @closed_coordinate_box R d a b x.
  move=> x hx i.
  have hEndpoint := @hx i.
  rewrite (@hEntries i) in hEndpoint.
  case: hEndpoint=> ->; apply/andP; split; try exact: lexx;
    exact: ltW (@hStrict i).
have [I [vertices [_ [_ [_ [_ hIntegral]]]]]] :=
  @scalar_rectangle_integral_polyhedral_decomposition R h2 f
    (@closed_coordinate_box_index R d a b)
    (@closed_coordinate_box_convex R d a b) hCorners.
have hDensity := (@scalar_rectangle_box_density_properties R h2 f hOrdered).1.
have hSet : @closed_coordinate_box R d lower upper=@closed_coordinate_box R d a b.
  by rewrite hLower hUpper.
have hCurrent : @current_scalar_rectangle R h2 f=
    @euclidean_characteristic_current R h2 d (@closed_coordinate_box R d a b) hMeas.
  apply: (eq_trans hDensity).
  exact: (@characteristic_current_set_congruence R h2 d d
    (@closed_coordinate_box R d lower upper) (@closed_coordinate_box R d a b)
    _ hMeas (e_lambda (@coordinate_basis R d) (ord_tuple d)) hSet).
by rewrite -hCurrent.
Qed.

(** Source for [open_coordinate_box_integral_current]:
    the proper open box and its compact closure
    determine the same actual current, so the
    integral simplex decomposition is valid on any
    original open source containing that closure,
    Federer 4.1.28, p. 385. No convexity
    of that original open source is assumed. *)
Theorem open_coordinate_box_integral_current (R : realType)
    (h2 : (1+1:R)!=0) m (a b : R_n R m)
    (G O : set (R_n R m))
    (hG : @is_euclidean_open_coordinate_box R m a b G)
    (hO : forall x, O x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) O x)
    (hClosedInside : @closed_coordinate_box R m a b `<=` O) :
  let Full := fun _ : R_n R m => True in
  let hFull := fun (x : R_n R m) (_ : True) => norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R m)) x in
  let K := @closed_coordinate_box_index R m a b in
  @integral_polyhedral_current_class R h2 m m O hO
    (@current_compact_index_in_open R m Full O K hClosedInside)
    (@open_euclidean_characteristic_current R h2 m O hO G
      (@open_coordinate_box_measurable R m a b G hG)).
Proof.
move=> Full hFull K.
pose hGM := @open_coordinate_box_measurable R m a b G hG.
pose hCM := @euclidean_smooth_compact_lebesgue_measurable R m Full K.
have hIntegral := @closed_coordinate_box_integral_current R h2 m a b hG.1 hCM.
have hRestricted := @integral_polyhedral_current_open_restriction R h2 m m
  Full O hFull hO (fun _ _ => Logic.I) K hClosedInside
  (@euclidean_characteristic_current R h2 m (smooth_compact_carrier K) hCM) hIntegral.
have hGC : G `<=` smooth_compact_carrier K.
  move=> x hx i; have /andP [hLow hHigh] := (hG.2 x).1 hx i.
  apply/andP; split; exact: ltW.
have hSame := @characteristic_current_nested_null_difference R h2 m m
  G (smooth_compact_carrier K) hGM hCM
  (e_lambda (@coordinate_basis R m) (ord_tuple m)) hGC
  (@proper_coordinate_box_null_boundary R m a b G hG).
change (@euclidean_characteristic_current R h2 m G hGM=
  @euclidean_characteristic_current R h2 m (smooth_compact_carrier K) hCM) in hSame.
have hOriginal := congr1 (@current_open_restriction R h2 m m O Full hO hFull
  (fun _ _ => Logic.I)) hSame.
change (@open_euclidean_characteristic_current R h2 m O hO G hGM=
  @current_open_restriction R h2 m m O Full hO hFull (fun _ _ => Logic.I)
    (@euclidean_characteristic_current R h2 m (smooth_compact_carrier K) hCM)) in hOriginal.
by rewrite hOriginal.
Qed.
