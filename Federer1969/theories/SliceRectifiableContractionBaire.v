(** Federer (1969), 4.3.8 (1), p. 444: "(H^m ^ xi) restricted F^# phi =
    H^m ^ (xi restricted <phi o f, /\^n ap Df>) for every bounded Baire
    form phi of degree n on R^n", stated by the action on every psi in
    D^(m-n)(U) as in federer_4_3_8_1_test_form.  Federer proves (1) for
    phi in D^n(R^n) only; the extension to bounded Baire forms is a
    supplied proof detail: for fixed psi the class of Baire forms phi
    whose radial truncations r_B o phi (B > 0) satisfy (1) contains the
    continuous forms (SliceRectifiableContractionGenerator) and is
    closed under pointwise limits (SliceRectifiableContractionClosure),
    hence contains all Baire forms (2.2.15, p. 70); for phi bounded by
    B0, r_(B0+1) o phi = phi. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormOpenDomainLaws NormDifferentialLinear InnerNorm
  InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct HausdorffMeasure MeasureUP MeasureIntegralUP
  ExteriorGrading ExteriorHomogeneousProducts AlternatingForms
  AlternatingDual AlternatingPairing AlternatingProduct ExteriorMaps
  LeftInterior ScalarCoefficients LipschitzUP
  SmoothCompactSet SmoothTestSpaces SmoothFormPullbackUP
  SmoothFormPullbackSealed SummableRealFunctionUP CurrentSpaces
  FlatCurrentsUP CurrentTestFormProduct CurrentContraction
  CurrentDegreeTransport CurrentCartesianZeroSwapSlice
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat CurrentRectifiableSourceSupport
  EuclideanBlockLinearMaps MapSliceTopAction MapSliceCurrent
  MapSliceSmoothContraction MapSliceSupport SliceGraphMaps
  SliceGraphCurrents SliceRectifiableAlgebra SliceRectifiableDifferential
  SliceRectifiableGraphAction SliceRectifiableProjectionAction
  SliceRectifiableTestBaire PartialFunctionPostcomposition
  PartialAbsolutePartsGraph MeasureIntegralAbsolute
  MeasureIntegralGraphEquivalence
  SummableRealArithmetic NormClassZeroWhole CurrentLipschitzCompactImage
  CurrentContinuousTestApproximation CurrentCoefficientNorms MapSliceBallForm
  SliceRectifiableContractionTest SliceRectifiableTopForm
  SliceRectifiableContractionScalar SliceRectifiableContractionClosure
  PointwiseLimit BaireFunctionUP BaireFunctions BairePostcomposition
  SliceRectifiableRetraction SliceRectifiableContractionGenerator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableContractionBaire.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation Z:=(R_n R (N+n)).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ:=(inner_norm (@euclidean_inner_productP R (N+n))).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNZ:=(inner_norm_real_norm
  (@euclidean_inner_productP R (N+n))).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n)).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hFullY:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Local Notation A:=(A_m Y R^o n).
Local Notation DY:=(@current_test_space R h2 n FullY hFullY n).
Local Notation tY phi:=(@current_test_value R h2 n FullY hFullY n phi).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable T:@current_space R h2 N U hU (k+n).
Hypothesis hT:@is_current_rectifiable_source R h2 N (k+n) U hU xi T.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation tX d psi:=(@current_test_value R h2 N U hU d psi).
Local Notation V:=(@slice_graph_domain R N n U).
Local Notation hV:=(@slice_graph_domain_open R N n U hU).
Local Notation G:=(@slice_graph_map R N n F).
Local Notation hGI:=(@slice_graph_image R N n U F).
Local Notation hGL:=(@slice_graph_lipschitz R N n U hU F hF).
Local Notation q:=(@euclidean_last_block R N n).
Local Notation hQL:=(@slice_graph_last_lipschitz R N n U hU).
Local Notation hq:=(@federer_4_3_7_last_class_infinity R N n U hU).
Local Notation hTF:=(@current_rectifiable_simple_density_flat R h2 N (k+n)
  U hU K xi T hXi hT).
Local Notation SF phi:=(@map_slice_form_contraction R h2 N n k U hU F hF
  T hTF phi).
Local Notation Df x:=(hom_as_linear (slice_rectifiable_differential xi F x)).
Local Notation E x:=(hom_as_linear (slice_rectifiable_graph_hom
  (slice_rectifiable_differential xi F x))).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Local Notation AM:=(real_norm_metric_space hAN).
Local Notation eta:=(@slice_rectifiable_contraction_field R h2 N n k xi F).
Local Notation I phi psi x:=(pairing (eta phi x) (tX k psi x)).
Local Notation P phi psi:=(is_measure_integral Hm
  (real_total_integrand (fun x=>I phi psi x))
  (@current_value R h2 N U hU k (SF phi) psi)%:E).
Local Notation r B v:=(@slice_rectifiable_retraction R A AN B v).

(** Source for [federer_4_3_8_1]: "(H^m ^ xi) restricted F^# phi =
    H^m ^ (xi restricted <phi o f, /\^n ap Df>) for every bounded Baire
    form phi of degree n on R^n", Federer 4.3.8 (1), p. 444: the right
    side is the current psi |-> int <xi restricted <phi o f, /\^n ap
    Df>, psi> dH^m of degree m - n = k (4.1.7, p. 355), stated by its
    integral action on every psi in D^k(U).  Direct formalisation; the
    passage from test forms to bounded Baire forms is a supplied proof
    detail (Baire induction, 2.2.15, p. 70, with 4.3.1, p. 436, and
    2.4.9, p. 85). *)
Theorem federer_4_3_8_1 (phi:Y->A)
    (hPhi:is_map_slice_bounded_baire_form h2 phi) (psi:DT k):
  is_measure_integral Hm (real_total_integrand (fun x=>
    pairing (eta phi x) (tX k psi x)))
    (@current_value R h2 N U hU k (SF phi) psi)%:E.
Proof.
have[J hJ]:=hTF.
pose G:=[set f:YT->AM|is_baire_function f /\
  forall B:R,0<B->P (fun y=>r B (f y)) psi].
have hRc B:0<B->continuous (fun v:AM=>(r B v:AM)).
  by move=>hB;exact:slice_rectifiable_retraction_continuous.
have hRb B v:0<B->AN (r B v)<=B.
  by move=>hB;exact:(@slice_rectifiable_retraction_bound R A AN hAN B hB v).
have hG:is_baire_class G.
  move=>f g hf hfg.
  have hg:=baire_function_pointwise_limit (fun j=>(hf j).1) hfg.
  split=>// B hB.
  apply:(@slice_rectifiable_contraction_closure R h2 N n k U hU K xi hXi T
    hT F hF J hJ psi (fun j y=>r B (f j y)) (fun y=>r B (g y)) B).
  - move=>j;split;first exact:(baire_continuous_postcomposition (hRc B hB)
      (hf j).1).
    by exists B;split;[exact:ltW|move=>y;exact:hRb].
  - split;first exact:(baire_continuous_postcomposition (hRc B hB) hg).
    by exists B;split;[exact:ltW|move=>y;exact:hRb].
  - by move=>j;exact:((hf j).2 B hB).
  - by move=>j x _;exact:hRb.
  move=>x _ eps heps.
  exact:(slice_rectifiable_pointwise_eps
    (pointwise_limit_continuous_postcomposition hfg (hRc B hB)) (F x) heps).
have hC f:continuous f->G f.
  move=>hf;split;first exact:continuous_baire_function.
  move=>B hB.
  apply:(@slice_rectifiable_contraction_generator R h2 N n k U hU K xi hXi T
    hT F hF J hJ psi (fun y=>r B (f y)) B).
  - by move=>y;apply:continuous_comp;[exact:hf|exact:hRc].
  - exact:ltW.
  by move=>y;exact:hRb.
have[B0 [hB00 hB0]]:=hPhi.2.
have hB1:0<B0+1 by lra.
have hphiG:=baire_family_least (baire_functions_specification YT AM) hG hC
  hPhi.1.
have:=hphiG.2 _ hB1.
suff->:(fun y=>r (B0+1) (phi y))=phi by [].
apply:funext=>y;apply:slice_rectifiable_retraction_fixed=>//.
by have:=hB0 y;lra.
Qed.
End SliceRectifiableContractionBaire.
