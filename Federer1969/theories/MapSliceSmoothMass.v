(** Federer (1969), 4.3.1, pp. 436-437: the smooth estimates behind the
    limit at the top of p. 437.  For a map g : U -> R^n of class
    infinity with ||Dg(x)|| <= L for x in K, and for T in F_(m,K)(U),
    m = k + n, we prove
      M(g#(T restricted psi)) <= L^n C(m,k) sup_K ||psi|| M(T),
      M(T restricted g^# phi) <= C(m,k) L^n M(phi) M(T),
      F_K(T restricted g^# phi) <= 2^(m+1) L^n M(phi) F_K(T).
    These replace the estimates of p. 436 with Lip(g|K) by estimates
    with sup_K ||Dg||; the limit on p. 437 needs this, because
    Lip(f_j|K) need not be bounded in j.  The smooth image of 4.1.7,
    p. 359, is identified with the image of 4.1.14, p. 371, and its mass
    is bounded by the derivative bound on the support (4.1.7, 1.8.1);
    the flat estimate follows from the decomposition of 4.1.24 as on
    p. 436. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanHomOperator
  LipschitzUP SmoothCompactSet SmoothFunctionTopology
  SmoothFunctionSeminormFamily SmoothDerivativeSeminormUP SmoothTestSpaces
  CurrentDomain CurrentSpaces CurrentCoefficientNorms CurrentMassUP
  CurrentMassSealed ExtendedSupremumUP ExtendedRealOrderTopology
  CurrentMassBasic CurrentMassRepresentation CurrentFiniteMassRepresentation
  CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentGlobalComassSealed
  CurrentGlobalComassBound CurrentFormBinomialWedge CurrentContraction
  CurrentContractionSupport CurrentTestFormProduct
  CurrentRepresentableSmoothProducts CurrentMapDifferential
  CurrentCompactPushforwardAlgebra CurrentSmoothPushforwardMassBound
  CurrentCompactLipschitzPushforwardSealed
  CurrentCompactLipschitzPushforwardSmooth
  CurrentFlatLipschitzPushforwardSealed FlatCurrentSmoothContraction
  CurrentBoundary CurrentTestExteriorDerivative FlatCurrentsUP
  FlatCurrentBoundary FlatCurrentFinite CurrentFlatNorm
  CurrentFlatFormSeminormLaws CurrentFlatDualSeminormSealed
  CurrentFlatDualSeminormBasic FlatCurrentAttainedFlatFilling
  MeasureUP MeasureBasic MeasureSplit MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic
  MeasureCharacteristicIntegral CharacteristicFunctionUP AlternatingForms
  MapSliceTopAction MapSliceImage MapSliceFlatBound MapSliceCurrent
  MapSliceBoundaryVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceSmoothMass.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT:=(current_domain R N U).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).
Local Notation AN d:=(@current_form_comass R h2 N d).
Local Notation A:=(A_m Y R^o n).
Local Notation AY:=(@current_form_comass R h2 n n).
Local Notation hE d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation hD d:=(@current_smooth_derivative_laws R h2 N U hU d).
Local Notation nu d:=(smooth_function_derivative_seminorm (hD d)).
Local Notation inc d:=(smooth_test_inclusion (hE d)).
Local Notation contract psi T:=
  (@current_contraction R h2 N k n U hU (inc k psi) T).
Local Notation spt d:=(@current_support R h2 N U hU d).
Local Notation Op:=(@euclidean_operator_norm R N n).

(** Source for [map_slice_contraction_mass_bound]: M(T restricted psi)
    <= C(m,k) sup {||psi(x)|| : x in K} M(T) for spt T in K, from
    (T restricted psi)(chi) = T(psi wedge chi), 4.1.7, p. 355, and
    ||psi wedge chi|| <= C(m,k) ||psi|| ||chi||, 1.8.1, p. 39; used for
    the smooth estimates behind Federer 4.3.1, p. 437.  Supporting
    lemma. *)
Lemma map_slice_contraction_mass_bound (K:smooth_compact_set hNX U)
    (T:C (k+n)) (hK:spt (k+n) T `<=` smooth_compact_carrier K) (massT:R)
    (hMass:M (k+n) T=massT%:E) (psi:DT k):
  (M n (contract psi T)<=
    ('C(k+n,k)%:R*nu k K 0%N (inc k psi)*massT)%:E)%E.
Proof.
have hFinite:(M (k+n) T< +oo)%E by rewrite hMass;exact:ltry.
have hT:=@current_finite_mass_representation R h2 N (k+n) U hU T hFinite.
pose mu:=@NormalisedCurrent.measure R h2 N (k+n) U hU T hT.
have hRep:=@NormalisedCurrent.laws R h2 N (k+n) U hU T hT.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws hRep).
have hTotal:mu setT=massT%:E.
  by rewrite /mu -(@current_represented_mass_total R h2 N (k+n) U hU T hT).
have hChar:is_characteristic_function (@setT UT) (fun _:UT=>(1:R)).
  by constructor=>[x _ //|x hx];exfalso;exact:hx I.
have hOne:=@measure_characteristic_integral R UT mu hm setT
  (fun _=>1) hChar (measure_measurable_whole hm).
rewrite hTotal in hOne.
pose c:='C(k+n,k)%:R*nu k K 0%N (inc k psi).
have hC:=@real_total_integral_scale R UT mu hm (fun _=>1) massT c hOne.
apply:(extended_supremum_least (@CurrentMass.laws R h2 N n U hU _))=>z.
move=>[chi [hChi <-]].
rewrite lee_fin current_contraction_evaluation.
apply:le_trans (ler_norm _) _.
apply:(map_slice_represented_value_bound hC)=>x hx.
have hPoint:=(@current_global_comass_bound R h2 N n U
  (@current_test_value R h2 N U hU n chi) 1).1 hChi.
rewrite (current_test_form_product_values _ _ (set_valP x)) mulr1.
apply:le_trans (current_comass_binomial_wedge h2 _ _) _.
apply:ler_wpM2l;first exact:ler0n.
rewrite -[nu k K 0%N (inc k psi)]mulr1.
apply:ler_pM.
- exact:(real_seminorm_nonnegative
    (@current_form_comass_real_norm R h2 N k).1).
- exact:(real_seminorm_nonnegative
    (@current_form_comass_real_norm R h2 N n).1).
- exact:(map_slice_smooth_value_bound _ (hK _ hx)).
- exact:hPoint _ (set_valP x).
Qed.

Variable g:X->Y.
Hypothesis hGLocal:@is_locally_metric_lipschitz R XT YT U g.
Hypothesis hg:norm_class_all_orders hNX hNY U g.
Local Notation hImage:=(fun (x:X) (_:U x)=>I).
Local Notation Dg x:=(@current_map_differential R N n U g x).

(** Source for [map_slice_smooth_image_mass]: M(g#(T restricted psi))
    <= L^n C(m,k) sup_K ||psi|| M(T) for g of class infinity with
    ||Dg(x)|| <= L for x in K, by 4.1.7, p. 359, and 1.8.1, p. 39; the
    image of 4.1.14, p. 371, used in Federer 4.3.1, p. 435, is the
    smooth image.  Supporting lemma for 4.3.1, p. 437. *)
Lemma map_slice_smooth_image_mass (K:smooth_compact_set hNX U)
    (T:C (k+n)) (hFlat:@is_flat_current_supported_in R h2 N (k+n) U hU K T)
    (hTF:@is_flat_current R h2 N (k+n) U hU T) (massT:R)
    (hMass:M (k+n) T=massT%:E) (psi:DT k) (L:R):
  0<=L->(forall x,smooth_compact_carrier K x->Op (Dg x)<=L)->
  (@CurrentMass.value R h2 n n Full hFull
    (@map_slice_image R h2 N n k U hU g hGLocal T hTF psi)<=
    (L^+n*('C(k+n,k)%:R*nu k K 0%N (inc k psi)*massT))%:E)%E.
Proof.
move=>hL hDer.
have hCF:=@flat_current_smooth_contraction_supported R h2 N k n U hU K
  (inc k psi) T hFlat.
rewrite /map_slice_image.
rewrite (@CurrentFlatLipschitzPushforward.compact_value R h2 N n n U Full
  hU hFull g hImage hGLocal (contract psi T)
  (map_slice_contraction_flat psi hTF) K hCF).
rewrite (@current_compact_lipschitz_pushforward_smooth R h2 N n n U Full
  hU hFull g hImage hGLocal K (contract psi T) hCF hg).
have hSpt:=@flat_current_supported_support R h2 N (k+n) U hU K T hFlat.
have hFinite:(M (k+n) T< +oo)%E by rewrite hMass;exact:ltry.
have hT:=@current_finite_mass_representation R h2 N (k+n) U hU T hFinite.
have hS:=@current_contraction_represented R h2 N k n U hU (inc k psi) T hT.
apply:le_trans (@current_smooth_pushforward_mass_bound_on_support R h2 N n n
  U Full hU hFull (contract psi T) g hImage hg _ hS L hL _) _.
  move=>x hx;apply:hDer;apply:hSpt.
  exact:(@current_contraction_support_subset R h2 N k n U hU (inc k psi) T
    x hx).
rewrite EFinM;apply:lee_wpmul2l;first by rewrite lee_fin exprn_ge0.
exact:(map_slice_contraction_mass_bound hSpt hMass psi).
Qed.

(** Source for [map_slice_smooth_functional_value_bound]: |[T
    restricted g^# phi](psi)| <= M(phi) L^n C(m,k) sup_K ||psi|| M(T)
    for g of class infinity with ||Dg|| <= L on K, the smooth form of
    the estimate "||T restricted f^# phi|| <= Lip(f|K)^n ||T||
    restricted (||phi|| o f)" of Federer 4.3.1, p. 436, needed at the
    top of p. 437.  Supporting lemma. *)
Lemma map_slice_smooth_functional_value_bound (K:smooth_compact_set hNX U)
    (T:C (k+n)) (hFlat:@is_flat_current_supported_in R h2 N (k+n) U hU K T)
    (hTF:@is_flat_current R h2 N (k+n) U hU T) (massT:R)
    (hMass:M (k+n) T=massT%:E) (phi:Y->A) (B L:R) (psi:DT k):
  is_map_slice_bounded_baire_form h2 phi->(forall y,AY (phi y)<=B)->
  0<=L->(forall x,smooth_compact_carrier K x->Op (Dg x)<=L)->
  `|@map_slice_functional R h2 N n k U hU g hGLocal T hTF phi psi|<=
    B*(L^+n*('C(k+n,k)%:R*nu k K 0%N (inc k psi)*massT)).
Proof.
move=>hPhi hB hL hDer.
have hB0:0<=B:=le_trans (real_seminorm_nonnegative
  (@current_form_comass_real_norm R h2 n n).1 (phi 0)) (hB 0).
have hQ:=@map_slice_image_flat R h2 N n k U hU g hGLocal T hTF psi.
have[w [_ [hMQ hTop]]]:=map_slice_top_action_bound hQ hPhi.1 hB0 hB.
rewrite /map_slice_functional normrM normrX normrN1 expr1n mul1r.
apply:(le_trans hTop);apply:ler_wpM2l=>//.
rewrite -lee_fin -hMQ.
exact:(map_slice_smooth_image_mass hFlat hTF hMass psi hL hDer).
Qed.
End MapSliceSmoothMass.
