(** Federer (1969), 4.3.14, pp. 453–454. Compare the signed radial
    slice integral and the actual ray product on a punctured test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm InnerNormalization
  HilbertFormCompactness ExteriorHomogeneousProducts
  EuclideanOneCoordinate EuclideanRadialDifferential EuclideanLebesgueDimensions
  CurrentSpaces CurrentDegreeTransport CurrentDegreeTransportSupport CurrentSupportGeometry CurrentSupportAgreement
  CurrentIntegrationCriterion CurrentDilation CurrentCompactPushforwardAlgebra
  CurrentPushforwardDataIndependence FlatCurrentsUP
  MapSliceLocalFlat SliceLocalFibreSupport SlicePropertiesIntegral
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality
  SummableRealArithmetic MeasureSubsetIntegral MeasureIntegralUniqueness
  SummableRealFunctionUP RealSubsetIntegralGraph
  CurrentConeRadialProduct CurrentConeRadialProductAction CurrentConeRadialSmooth CurrentConeRadialTest
  CurrentConeRadialOrientation CurrentConeRadialSliceIntegral CurrentConeRadialSliceAction InteriorOneDegree.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialReconstructionAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X p := (R_n R p).
Local Notation ip p := (@euclidean_inner_productP R p).
Local Notation N p := (inner_norm (ip p)).
Local Notation hN p := (inner_norm_real_norm (ip p)).
Local Notation XT p := (real_norm_metric_space (hN p)).
Local Notation U p := (@setT (X p)).
Local Notation hU p := (fun (x : X p) (_ : True) => norm_full_domain_interior (N p) x).
Local Notation C j := (@current_space R h2 n (U n) (hU n) j).
Local Notation DT j := (@current_test_space R h2 n (U n) (hU n) j).
Local Notation cv j := (@current_value R h2 n (U n) (hU n) j).
Local Notation tv j := (@current_test_value R h2 n (U n) (hU n) j).
Local Notation spt j := (@current_support R h2 n (U n) (hU n) j).
Local Notation tspt j := (@current_test_support R h2 n j (U n) (hU n)).
Local Notation m := (k+1)%N.
Local Notation d := (1+k)%N.
Local Notation e := (etrans (addnC 1 k) (addn1 k)).
Local Notation eM := (addnC 1 k).
Local Notation f := (@euclidean_radial_norm R n).
Local Notation hf := (@current_cone_radial_lipschitz R n).
Local Notation Ttr j q ab := (@current_test_degree_transport R h2 n (U n) (hU n) j q ab).
Local Notation Tr := (@current_degree_transport R h2 n (U n) (hU n) m d (addnC k 1)).
Local Notation Rep j := (@is_integration_representable_current R h2 n j (U n) (hU n)).
Local Notation LF T := (@is_locally_flat_current R h2 n m (U n) (hU n) T).
Local Notation E := (@euclidean_one_embed R).
Local Notation t y := (@euclidean_one_project R y).
Local Notation Sh T hT y := (@map_slice_local R h2 n 1 k (U n) (hU n) f hf T hT y).
Local Notation At T hT y A := (@is_map_slice_local_at R h2 n 1 k (U n) (hU n) f hf T hT y A).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (euclidean_lebesgue_is_measure R 1).
Local Notation Pos := [set y : X 1 | 0 < t y].
Local Notation Dil Q hQc r := (@current_compact_map_pushforward R h2 n n (U n) (U n)
  (hU n) (hU n) (@current_dilation_map R n r) (@current_dilation_image R n r)
  (@current_dilation_smooth R n r) k Q hQc).

(** Federer (1969), 4.3.14, pp. 453–454. Both terms realize the
    same integral. The range of [f=|·|] and the support of the
    original slice from 4.3.1, p. 437, restrict it to positive
    radii for this test. *)
Lemma current_cone_radial_reconstruction_action (T : C m) (hT : LF T) (hR : Rep m T)
    (Q : C k) (hQ : spt k Q `<=` [set x : X n | N n x = 1])
    (hQc : @compact (XT n) (spt k Q)) (hQR : Rep k Q) :
  current_has_radial_orientation hR ->
  (forall (r : R) (hr : 0<r), At T hT (E r) (@current_dilation R h2 n k r hr Q)) ->
  forall phi : DT d, ~ tspt d phi 0 ->
  cv d (Tr T) phi = cv d (@current_cone_radial_product R h2 n k Q hQ) phi.
Proof.
move=> hRad hAll phi hOff.
pose phi' := Ttr d k.+1 e phi.
have hOff' : ~ tspt k.+1 phi' 0 by rewrite /phi' current_test_degree_transport_support.
have [psi [hPsi hSPsi]] := @current_cone_radial_test R h2 n k phi' hOff'.
have hPsiE x : tv k psi x = v_interior (inner_normalize (ip n) x) (form_reindex e (tv d phi x)).
  by rewrite hPsi /phi' current_test_degree_transport_values.
have hOffPsi : ~ tspt k psi 0 by move=> hx; exact: hOff' (hSPsi _ hx).
have [chi [hChi hSlice]] := @current_cone_radial_slice_integral R h2 n k T hT psi hOffPsi.
have hProduct := @current_cone_radial_product_action R h2 n k Q hQ hQc hQR phi psi hPsiE.
have hAction := @current_cone_radial_contraction_action R h2 n k T hR phi psi chi
  hRad hOff hOffPsi hPsiE hChi.
pose c := (-1 : R)^+k.
pose B y := c * cv k (Dil Q hQc (t y)) psi.
pose B0 y := if pselect (Pos y) then B y else 0.
have hOn y : Pos y -> B0 y = B y by rewrite /B0; case: pselect.
have hOffB y : ~ Pos y -> B0 y = 0 by rewrite /B0; case: pselect.
have hProdTotal := (@real_subset_integral_total R (X 1) Leb Pos B B0 _ hOn hOffB).1 hProduct.
have hSliceSigned := @real_total_integral_scale R (X 1) Leb hLeb
  (fun y => cv k (Sh T hT y) psi) (cv m T chi) c hSlice.
have hAE := @federer_4_3_1_slice_locally_flat R h2 n 1 k (U n) (hU n) f hf T hT.
have hEq : measure_almost_equal Leb
    (real_total_integrand (fun y => c * cv k (Sh T hT y) psi))
    (real_total_integrand B0).
  apply: (measure_almost_everywhere_mono hLeb _ hAE)=> y [hy _].
  have hVal : c * cv k (Sh T hT y) psi = B0 y.
    case: (pselect (Pos y))=> hPos.
    - have hY := hAll (t y) hPos.
      rewrite euclidean_one_projectK in hY.
      have e1 := map_slice_local_at_unique hy hY.
      have e2 : @current_dilation R h2 n k (t y) hPos Q = Dil Q hQc (t y).
        exact: current_pushforward_data_independent.
      by rewrite (hOn y hPos) /B e1 e2.
    have hZero : cv k (Sh T hT y) psi = 0.
      apply: current_test_disjoint_support_zero=> x hx hS.
      have [hFx _] := @slice_local_fibre_support R h2 n 1 k f hf T hT y (Sh T hT y) hy x hx.
      have eNorm := congr1 (@euclidean_one_project R) hFx.
      rewrite /euclidean_radial_norm euclidean_one_embedK in eNorm.
      have ht0 : t y <= 0 by rewrite leNgt; apply/negP.
      have hn : N n x = 0.
        apply/eqP; rewrite eq_le inner_norm_nonnegative andbT eNorm; exact: ht0.
      have hx0 : x=0 by apply/eqP; rewrite -(inner_norm_eq0 (ip n) x) hn eqxx.
      apply: hOffPsi; by rewrite -hx0.
    by rewrite hZero mulr0 (hOffB y hPos).
  exists (B0 y)%:E; split; apply/real_total_integrand_graph; by rewrite ?hVal.
have h := EFin_inj (measure_integral_unique
  (measure_integral_almost_equal hLeb hSliceSigned hEq) hProdTotal).
rewrite current_degree_transport_evaluation
  (Prop_irrelevance (esym (addnC k 1)) eM).
exact: (etrans hAction h).
Qed.
End CurrentConeRadialReconstructionAction.
