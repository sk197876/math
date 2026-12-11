(** Giusti (2003), section 10.2, equations (10.25) and
    (10.29).  Subtract the normal affine map on the original
    half-cube.  The centred gradient square is unchanged,
    and the right-hand side is the square about that map's
    constant gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom HomInnerCoordinates EuclideanStiefelInnerSplitting
  EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  EllipticFiniteTestIntegrals FiniteMeasureBoundedNorm SummableRealArithmetic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality AdmissibleDeformationRectifiableRestriction
  CurrentMapDifferential.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryTangentialDerivativeIteration BoundaryHalfCubeDilation.
From Giusti2003 Require Import BoundaryHalfCubeGradientDecay BoundaryNormalAffineTrace
  BoundaryNormalAffineTests BoundaryTraceSubtraction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeGradientOscillation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation e := (@coordinate_basis R m).
Local Notation coord F i j := (fun x : X => F x (e i) j).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Local Notation sq F := (fun x : X => (NH (F x))^+2).
Variables (A : S_m H R^o 2) (M0 c a : R).
Hypotheses (hMC : 0 < M0) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation TD r u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (a^+j*r)) 0%N u F).
Local Notation mass t := (t*(2*t)^+n).

Theorem giusti_10_29_half_cube_gradient_oscillation :
  exists C : R, 0 <= C /\
  forall r t, 0 < r -> 0 < t -> t <= r ->
  forall (u : X -> Y) (F : X -> H) b, TD r u F ->
  forall xi : Y,
    let P := @giusti_10_25_normal_affine_gradient R n k xi in
    I (Q r) (sq (fun x => F x-P)) b ->
    exists (vmean : 'I_m -> 'I_k -> R) b1,
      (forall i j, I (Q t) (coord F i j) (vmean i j* mass t)) /\
      I (Q t) (fun x => \sum_i \sum_j (coord F i j x-vmean i j)^+2) b1 /\
      b1 <= C*(t/r)^+m.+2*b.
Proof.
have [S [T [_ [hT hDecay]]]] := @giusti_10_28_half_cube_gradient_decay R n k A M0 c a
  hMC hc ha ha1 hA hRank.
exists T; split=> // r t hr ht htr u F b hData xi P hb.
have [v [hV hD]] := @giusti_10_25_normal_affine_trace R n k A a r hr xi.
pose D := @current_map_differential R m k setT v.
pose W x := u x-v x.
pose G x := F x-D x.
have hG : TD r W G :=
  @giusti_10_25_homogeneous_trace_subtraction R n k A
    (fun j => @giusti_10_20_full_cube R n (a^+j*r)) 0%N u v F D hData hV.
have hEq x (hx : Q r x) : G x = F x-P.
  exact (congr1 (fun z : H => F x-z) (hD x hx).2).
have hbG : I (Q r) (sq G) b.
  apply: (@measure_integral_almost_equal R E (mu (Q r)) (hM (Q r)) _ _ _ hb).
  apply: (@measure_almost_everywhere_mono R E (mu (Q r)) (hM (Q r)) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hm (Q r)))=> x hx.
  by exists ((NH (G x))^+2)%:E; rewrite !real_total_integrand_graph hEq.
have [gmean [b0 [b1 [hMean [_ [hB1 [_ hB]]]]]]] := @hDecay r t hr ht htr W G b hG hbG.
pose mean i j := gmean i j+P (e i) j.
have hSub := @giusti_10_7_half_cube_nested R n t r htr.
have hMass : mu (Q t) setT = (mass t)%:E.
  by rewrite /measure_restrict setIT; exact: (@giusti_10_7_half_cube_volume R n t ht).2.
have hTransfer f g d0 : (forall x, Q t x -> f x=g x) -> I (Q t) f d0 -> I (Q t) g d0.
  move=> hAgree h0.
  apply: (@measure_integral_almost_equal R E (mu (Q t)) (hM (Q t)) _ _ _ h0).
  apply: (@measure_almost_everywhere_mono R E (mu (Q t)) (hM (Q t)) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hm (Q t)))=> x hx.
  by exists (f x)%:E; rewrite !real_total_integrand_graph hAgree.
have hShift x i j : Q t x -> coord G i j x = coord F i j x-P (e i) j.
  move=> hx; rewrite hEq; last exact: hSub x hx.
  have e0 : (F x-P) (e i)+P (e i) = F x (e i) by rewrite -hom_addE subrK.
  have e1 := congr1 (fun y : Y => y j) e0.
  by rewrite ffunE in e1; rewrite -e1 addrK.
exists mean,b1; split.
- move=> i j.
  have hC := @finite_measure_constant_integral R E (mu (Q t)) (hM (Q t)) (mass t) (P (e i) j) hMass.
  have hC0 : I (Q t) (fun _ => P (e i) j) (P (e i) j* mass t).
    by apply: (measure_integral_graph_equivalent _ hC)=> x z; rewrite real_total_integrand_graph.
  have h := @real_total_integral_add R E (mu (Q t)) (hM (Q t)) _ _ _ _ (hMean i j) hC0.
  rewrite -mulrDl in h.
  apply: (@hTransfer (fun x => coord G i j x+P (e i) j) (coord F i j) _ _ h)=> x hx.
  by rewrite hShift // subrK.
split; last exact: hB.
apply: (@hTransfer _ _ _ _ hB1)=> x hx.
apply: eq_bigr=> i _; apply: eq_bigr=> j _.
rewrite hShift // /mean; ring.
Qed.
End BoundaryHalfCubeGradientOscillation.
