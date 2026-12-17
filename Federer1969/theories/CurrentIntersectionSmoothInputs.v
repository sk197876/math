(** Federer (1969), 4.3.20, p. 461. For smooth density
    factors the triangular Lebesgue substitution gives the
    printed signed integral identity on every compact test. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockCoordinates EuclideanBlockLinearMaps ExteriorGrading FiniteCoordinates
  FiniteExteriorPowers AlternatingForms AlternatingPairing AlternatingProduct AlternatingDual
  ScalarCoefficients ExteriorHomogeneousProducts SmoothTestSpaces CurrentSpaces CurrentVectorSpaces
  CurrentDensityAction CurrentDensityUniqueness CurrentSmoothLebesgue CurrentSmoothDuality CurrentDualityCoefficients
  CurrentConstantFields EuclideanFundamentalCurrent CurrentAmbientCartesianProduct CurrentCartesianVectorProduct
  EuclideanLebesgueDimensions MeasureUP ProductMeasure SummableRealArithmetic
  CurrentIntersectionMaps CurrentIntersectionSmoothFibreMaps CurrentIntersectionSmoothTests
  CurrentIntersectionSmoothPairing CurrentIntersectionProductVolume
  CurrentIntersectionLebesgueSubstitution CurrentIntersectionSmoothProductDensity MapSliceBallForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSmoothInputs.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n l d : nat.
Hypothesis hl : (l<=n)%N.
Local Notation j := (n-l)%N.
Local Notation k := (j+d)%N.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation DT i a := (@current_test_space R h2 i (U i) (hU i) a).
Local Notation TV i a := (@current_test_value R h2 i (U i) (hU i) a).
Local Notation Ev i a := (@current_value R h2 i (U i) (hU i) a).
Local Notation V a := (@current_vector_smooth_space R h2 n (U n) (hU n) a).
Local Notation vv a := (@current_vector_smooth_value R h2 n (U n) (hU n) a).
Local Notation inc i a := (smooth_test_inclusion (@current_smooth_space_laws R h2 i (U i) (hU i) a)).
Local Notation L a := (@current_smooth_lebesgue_map R h2 n a).
Local Notation Cart a b := (@current_cartesian_vector_product R n n a b).
Local Notation Prod a b := (@current_ambient_cartesian_product R h2 n n a b).
Local Notation J := (@euclidean_block_join R n n).
Local Notation H := (@current_intersection_substitution_map R n).
Local Notation f := (@current_intersection_difference R n).
Local Notation q := (@euclidean_last_block_map R n n).
Local Notation df := (hom_as_linear f).
Local Notation dq := (hom_as_linear q).
Local Notation dH := (hom_as_linear H).
Local Notation s := ((-1:R)^+((n+k) * l)%N).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation Top := (@euclidean_fundamental_current R h2 n).
Local Notation etaTop := (@current_constant_vector R h2 n (U n) (hU n) n top).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation Pair := (product_measure hm hm).
Local Notation wedgeF := (form_wedge h2 (scalar_bilinear R)).

Local Lemma intersection_smooth_top : L n etaTop = Top.
Proof.
have h := @current_smooth_lebesgue_action R h2 n n etaTop.
have eValue : vv n etaTop = (fun _ : X n => top).
  by apply: funext=> x; exact: current_constant_vector_values.
apply: (@current_density_action_unique R h2 n n mu (fun _ => top)).
- by rewrite -eValue.
- exact: euclidean_fundamental_current_action.
Qed.

Variables (e : (n+d=k+l)%N) (xi : V k) (eta : V l).
Variable rho : DT M d.
Local Notation psi := (@current_smooth_duality_lower R h2 n l hl (U n) (hU n) eta).
Variable tau : DT M d.
Hypothesis hTau : forall w, TV M d tau w = A_m_dual dH (TV M d rho (H w)).
Variable theta : DT n n.
Local Notation A := (@current_intersection_original_test R h2 n j d rho l e theta).
Local Notation B := (@current_intersection_changed_test R h2 n j d psi tau (inc n n theta)).

Local Lemma intersection_smooth_inputs_pointwise x z :
  pairing (Cart k l (vv k xi x) (vv l eta (x-z))) (TV M (k+l)%N A (J (x,x-z))) =
  s * pairing (Cart k n (vv k xi x) top) (TV M (k+n)%N B (J (x,z))).
Proof.
rewrite (@current_intersection_original_test_values R h2 n j d rho l e theta).
have eF : f (J (x,x-z)) = z.
  by rewrite current_intersection_differenceE opprB addrCA subrr addr0.
rewrite eF.
pose a := TV n n theta z.
pose b := TV M d rho (J (x,x-z)).
pose c := pairing top a.
change (pairing (Cart k l (vv k xi x) (vv l eta (x-z)))
  (form_reindex e (wedgeF (A_m_dual df a) b)) =
  s * pairing (Cart k n (vv k xi x) top) (TV M (k+n)%N B (J (x,z)))).
have eForm : form_reindex e (wedgeF (A_m_dual df a) b) =
    c*:form_reindex e (wedgeF (A_m_dual df (map_slice_volume_form h2 n)) b).
  by rewrite {1}(@current_intersection_top_form_expansion R h2 n a) -/c linearZ
    (bilZl (form_wedge_bilinear h2 (X M) (scalar_bilinear R) n d)) linearZ.
rewrite eForm (bilZr (@pairing_bilinear R (X M) R^o (k+l)%N)).
rewrite (@current_intersection_smooth_fibre_pairing R h2 n k l d hl e erefl).
change (c * (s * pairing (vv k xi x) (form_reindex (erefl k)
  (wedgeF (@current_duality_lower_coefficient R h2 n l hl (vv l eta (x-z)))
    (A_m_dual (hom_as_linear (@current_intersection_diagonal R n)) b)))) =
  s * pairing (Cart k n (vv k xi x) top) (TV M (k+n)%N B (J (x,z)))).
rewrite (@current_intersection_changed_test_values R h2 n j d psi rho tau hTau (inc n n theta))
  (@current_intersection_product_volume_pairing R h2 n k).
have eQ : q (J (x,z)) = z by change ((euclidean_block_split (J (x,z))).2 = z); rewrite euclidean_block_joinK.
rewrite eQ -/a -/c (@current_intersection_changed_test_horizontal R h2 n j d psi rho x z).
rewrite (@current_smooth_duality_lower_values R h2 n l hl (U n) (hU n) eta (x-z) Logic.I).
by rewrite -/b [c * (s * _)]mulrCA.
Qed.

(** Source for [current_intersection_smooth_inputs]: the first
    and last double-integral expressions of Federer 4.3.20, p. 461.
    Both products are the original Cartesian currents. *)
Theorem current_intersection_smooth_inputs :
  Ev M (k+l)%N (Prod k l (L k xi) (L l eta)) A =
  s * Ev M (k+n)%N (Prod k n (L k xi) Top) B.
Proof.
pose a (xy : X n * X n) := pairing (Cart k l (vv k xi xy.1) (vv l eta xy.2))
  (TV M (k+l)%N A (J xy)).
pose b (xz : X n * X n) := pairing (Cart k n (vv k xi xz.1) (vv n etaTop xz.2))
  (TV M (k+n)%N B (J xz)).
have ha := @current_intersection_smooth_product_density R h2 n k l xi eta A.
have hb := @current_intersection_smooth_product_density R h2 n k n xi etaTop B.
rewrite intersection_smooth_top in hb.
have eI : (fun xz => a (xz.1,xz.1-xz.2)) = (fun xz => s * b xz).
  apply: funext=> [[x z]]; rewrite /a /b /=.
  rewrite (@current_constant_vector_values R h2 n (U n) (hU n) n top z Logic.I).
  exact: intersection_smooth_inputs_pointwise.
have hbScaled := @real_total_integral_scale R (X n * X n)%type Pair
  (product_measure_is_measure hm hm) b _ s hb.
rewrite -eI in hbScaled.
exact: (@current_intersection_lebesgue_substitution R n a _ _ ha hbScaled).
Qed.
End CurrentIntersectionSmoothInputs.
