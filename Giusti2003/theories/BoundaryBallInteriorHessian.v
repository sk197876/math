(** Giusti (2003), Proposition 10.1 and Theorem 10.3. Apply the
    fixed-step estimate on an interior cutoff, using translated
    coordinates to keep the same compact-test interface. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanCoordinateSplit FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP NormRegularity NormRegularityOperations
  HomCompositionDeterminant CurrentMapDifferential
  EllipticSystemForms SymmetricForms SymmetricOperatorNorm EuclideanRankOneInner
  EuclideanLebesgueDimensions EuclideanLebesgueTranslation
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  PartialFunctionBasic SummableRealFunctionUP ExtendedRealOrderLimit RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarLpFiniteSeminorm VectorDaniellHypotheses FiniteNormMetricPolish
  RealMetricBackground BorelFunctionUP BorelFunctionBasic.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryLocalisedVolumeHessian BoundaryNormalSecondEstimate
  BoundaryRoundPatchMeasure BoundaryVolumeEquationLift BoundaryChartZeroTraceTest
  BoundarySquareRestriction BoundaryQuotientComponentBound BoundaryTangentialGradientMoment
  BoundaryHessianFullMoment BoundaryWeakDerivativeAgreement.
From Giusti2003 Require Import BoundaryCentredPatchCutoff BoundaryInteriorPatchGeometry
  BoundaryBallRestrictedMass BoundaryZeroExtendedField BoundaryTranslatedVolumeEquation
  BoundaryTranslatedApproximation BoundaryTranslationWeakDerivative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryBallInteriorHessian.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation z := ((2*r)*:(e ord0)).
Local Notation B s := [set x : E | `|x| < s].
Local Notation U s := [set x : E | NX (x-z) < s].
Local Notation tau := (fun x : X => z+x).
Local Notation inv := (fun x : X => -z+x).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu Q := (measure_restrict Leb Q).
Local Notation hm Q := (measure_restrict_is_measure hLeb Q).
Local Notation nu := (mu (B r)).
Local Notation lambda := (mu half).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).
Local Notation L gamma := (total_scalar_lp gamma (2:R)%:E).
Local Notation N gamma := (finite_total_scalar_lp_norm gamma (2:R)%:E).
Local Notation SqH F := (fun x => (NH (F x))^+2).
Local Notation SqY F := (fun x => (NY (F x))^+2).
Local Notation d S f := (@current_map_differential R m k S f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation op := (symmetric_operator_norm GH.1 NS).
Local Notation cut V f := (@giusti_10_1_zero_field R E V (U r) f).
Local Notation shift V f := (cut V (fun x => f (inv x))).
Variable A : S_m H R^o 2.
Variables (M0 c0 : R).
Hypotheses (hM0 : 0 <= M0) (hA0 : (op A <= M0%:E)%E) (hc0 : 0 < c0)
  (hRank0 : forall v w, c0*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).

Theorem giusti_10_1_ball_interior_hessian r0 :
  0 < r0 -> r0 < r ->
  exists C (hP : forall x, B r0 x -> norm_domain_interior NX (B r0) x),
    0 <= C /\ measure_measurable Leb (B r0) /\
    forall (u g : X -> Y) (F : X -> H) (theta : nat -> X -> Y) a b g0 (a_j b_j : nat -> R),
      M nu YT u -> I nu (SqY u) a -> M nu HT F -> I nu (SqH F) b ->
      M nu YT g -> I nu (SqY g) g0 ->
      (forall phi, is_elliptic_system_test (B r) phi -> exists s : R,
        I nu (fun x => elliptic_form_value A (F x) (d (B r) phi x)) s /\
        I nu (fun x => dotY (g x) (phi x)) s) ->
      (forall j, is_elliptic_system_test (B r) (theta j)) ->
      (forall j, M nu YT (fun x => theta j x-u x) /\ I nu (SqY (fun x => theta j x-u x)) (a_j j)) ->
      (forall j, M nu HT (fun x => d (B r) (theta j) x-F x) /\
        I nu (SqH (fun x => d (B r) (theta j) x-F x)) (b_j j)) ->
      Lim a_j -> Lim b_j ->
      forall i l j, exists w : X -> R, L (mu (B r0)) w /\
        @has_weak_derivative R m (B r0) hP 1%N (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) w /\
        exists B0, I (mu (B r0)) (fun x => (w x)^+2) B0 /\ 0 <= B0 <= C*(b+g0).
Proof.
move=> hr0 h0r.
have [hU [hUH [hUM [_ _]]]] := @giusti_10_1_translated_interior_ball R n r r hr (lexx r).
have [hV [hVH [hVM [eV _]]]] := @giusti_10_1_translated_interior_ball R n r r0 hr (ltW h0r).
have eP : (B r0 : set E) = [set x : E | NX x < r0].
  by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
have hP x (hx : B r0 x) : norm_domain_interior NX (B r0) x.
  move: hx; rewrite eP; exact: @giusti_10_3_round_patch_interior R n r0 x.
have hPM : measure_measurable Leb (B r0).
  by rewrite eP; exact: @giusti_10_3_round_patch_measurable R n r0.
have [mass [hm0 hmP]] := @giusti_10_3_ball_restricted_mass R m r0 (B r0) hr0 (fun _ hx => hx).
have hmV : mu (U r0) setT=mass%:E.
  rewrite -eV /measure_restrict !setIT (@euclidean_lebesgue_translation R m z (B r0)).
  by have h := hmP; rewrite /measure_restrict setIT in h.
have [eta [J [K [L0 [hInf [hEta [hKC [hKM [hK0 [hOne
    [hEtaB [hOff [hL0 hJ]]]]]]]]]]]]] := @giusti_10_1_centred_patch_cutoff R m z r0 r h0r.
have hEtaH : norm_class_all_orders GX GS half eta.
  move=> j; exact: (@norm_class_open_restriction R X R^o NX NS GX GS setT half eta j
    (fun _ _ => Logic.I) (@giusti_8_5_flat_half_space_interior R n) (hInf j)).
have eH : (half `&` U r) = U r.
  apply/seteqP; split=> x; first by move=> [].
  by move=> hx; split=> //; exact: @hUH x hx.
have hVSub : U r0 `<=` (half `&` U r).
  rewrite eH; by move=> x hx; exact: lt_trans hx h0r.
have hAB p q : is_borel_function (fun x : E => (elliptic_form_value A p q : RT)).
  apply: continuous_borel_function; exact: cst_continuous.
have hSepV := @finite_norm_metric_separable R Y NY GY k (@coordinate_basis R k) (@coordinate_basisP R k).
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSepH := @finite_norm_metric_separable R H NH GH _ _ hBasis.
pose M1 := M0+1.
have hM1 : 0 < M1 by apply: lt_le_trans (@ltr01 R) _; rewrite /M1 lerDr.
have hA1 : (op A <= M1%:E)%E.
  apply: le_trans hA0 _.
  by rewrite lee_fin /M1 lerDl.
have hOp0 : (op (0%R : S_m H R^o 2) <= (0:R)%:E)%E.
  apply: (@symmetric_operator_norm_bound R H R^o NH GH.1 NS 2 _ 0).2=> t _.
  by rewrite sform_zeroE normr0.
have hLip x y (hx : U r x) (hy : U r y) : (op (A-A)%R <= (0*NX (y-x))%:E)%E.
  by rewrite subrr mul0r.
have hOsc x (hx : U r x) : (op (A-A)%R <= (c0/2)%:E)%E.
  rewrite subrr; apply: le_trans hOp0 _.
  by rewrite lee_fin divr_ge0 ?ltW ?ler0n.
pose alpha := c0/2.
pose C1 := 2*((2*M1+1)/alpha+1).
pose C2 := 2*((alpha+1)/alpha^+2).
pose count : R := ((n * m*k)%N)%:R.
pose Wcount : R := ((n*k+n * m*k)%N)%:R.
pose T0 := count*(C1*L0^+2+3*C2).
pose D0 := (Wcount*M1)^+2.
pose C := 2*T0+(c0^-1)^+2*(3*(k%:R)^+2*(1+D0*(2*T0))).
have hAlpha : 0 < alpha by rewrite /alpha divr_gt0 ?ltr0n.
have hC1 : 0 <= C1.
  exact: mulr_ge0 (ler0n R 2) (addr_ge0 (divr_ge0
    (addr_ge0 (mulr_ge0 (ler0n R 2) (ltW hM1)) ler01) (ltW hAlpha)) ler01).
have hC2 : 0 <= C2.
  exact: mulr_ge0 (ler0n R 2) (divr_ge0 (addr_ge0 (ltW hAlpha) ler01) (sqr_ge0 _)).
have hCount : 0 <= count by rewrite /count ler0n.
have hT : 0 <= T0 := mulr_ge0 hCount (addr_ge0 (mulr_ge0 hC1 (sqr_ge0 _)) (mulr_ge0 (ler0n R 3) hC2)).
have hC : 0 <= C.
  exact: addr_ge0 (mulr_ge0 (ler0n R 2) hT)
    (mulr_ge0 (sqr_ge0 _) (mulr_ge0 (mulr_ge0 (ler0n R 3) (sqr_ge0 _))
      (addr_ge0 ler01 (mulr_ge0 (sqr_ge0 _) (mulr_ge0 (ler0n R 2) hT))))).
exists C,hP; split=> //; split=> //.
move=> u g F theta a b g0 a_j b_j hu hau hF hbf hg hgg hW hSmooth hAE hDE hLA hLB i l j.
have hTY f c := @giusti_10_1_translate_zero_field_moment R n r hr Y dotY hY f c.
have hTH f c := @giusti_10_1_translate_zero_field_moment R n r hr H dotH hH f c.
have huT := hTY u a hu hau.
have hFT := hTH F b hF hbf.
have hgT := hTY g g0 hg hgg.
have hAp p := @giusti_10_1_translated_ball_approximation R n k r hr u F (theta p)
  (a_j p) (b_j p) (hSmooth p) (hAE p).1 (hAE p).2 (hDE p).1 (hDE p).2.
have hW0 := @giusti_10_1_translated_volume_equation R n k r hr A F g hW.
have hEq x (hx : U r x) : A=A /\ F (inv x)=shift H F x /\ g (inv x)=shift Y g x.
  by split=> //; split; rewrite giusti_10_1_zero_field_on.
have hWL := @giusti_10_3_weak_volume_equation_extend_test R m k half (U r) hUH hUM
  (fun _ => A) (fun _ => A) (fun x => F (inv x)) (shift H F)
  (fun x => g (inv x)) (shift Y g) hEq hW0.
have hWL' phi : is_elliptic_system_test (half `&` U r) phi -> exists s,
    I lambda (fun x => dotY (shift Y g x) (phi x)) s /\
    I lambda (fun x => elliptic_form_value A (shift H F x) (d setT phi x)) s.
  rewrite eH; exact: hWL.
have [W [hWT [BT [hBT hBnd]]]] :=
  @giusti_10_3_localised_volume_hessian R n k (@giusti_10_3_half_space_measurable R n) hSepV hSepH
    eta J L0 hEta hEtaH hL0 hEtaB hJ (U r) K hU hKC hK0 hOff
    (fun _ => A) (shift Y u) (shift Y g) (shift H F) M1 0 A c0 hAB hM1 (fun _ => hA1)
    hc0 hA1 hRank0 hLip hOsc hWL'
    (U r0) hV hVM hVSub (fun x hx => (@hOne x (ltW hx)).1) mass hm0 hmV
    (fun _ _ => hRank0) (fun p x => theta p (inv x)) a b g0 a_j b_j
    (lexx 0) (fun p => (hAp p).1) huT hFT hgT
    (fun p => conj (hAp p).2.1 (hAp p).2.2.1) (fun p => (hAp p).2.2.2) hLA hLB.
have hb : 0 <= b.
  have h := @total_integral_nonnegative R E lambda _ _ (hm half) (fun x => sqr_ge0 (NH (shift H F x))) hFT.2.
  by rewrite lee_fin in h.
have hg0 : 0 <= g0.
  have h := @total_integral_nonnegative R E lambda _ _ (hm half) (fun x => sqr_ge0 (NY (shift Y g x))) hgT.2.
  by rewrite lee_fin in h.
pose budget := b+g0.
have hbB : b <= budget by rewrite /budget lerDl.
have hgB : g0 <= budget by rewrite /budget lerDr.
pose T := count*(C1*L0^+2*b+3*C2*g0).
have hTm : T <= T0*budget.
  have e0 : T0*budget = count*((C1*L0^+2)*budget+(3*C2)*budget) by rewrite /T0; ring.
  rewrite e0; apply: (@ler_wpM2l R count hCount).
  exact: lerD (@ler_wpM2l R (C1*L0^+2) (mulr_ge0 hC1 (sqr_ge0 _)) _ _ hbB)
    (@ler_wpM2l R (3*C2) (mulr_ge0 (ler0n R 3) hC2) _ _ hgB).
have hBTB : BT <= C*budget.
  apply: le_trans hBnd _.
  have e0 : C*budget = 2*(T0*budget)+(c0^-1)^+2*(3*(k%:R)^+2*(budget+D0*(2*(T0*budget)))).
    by rewrite /C; ring.
  rewrite e0 !expr0n // ?mulr0 ?mul0r ?add0r ?addr0.
  match goal with
  | |- is_true (?lhs <= _) =>
      have eLeft : lhs = 2*T+(c0^-1)^+2*(3*(k%:R)^+2*(g0+D0*(2*T)))
        by rewrite /D0 /T /count /C1 /C2 /alpha; ring
  end.
  rewrite eLeft.
  have hT2 : 2*T <= 2*(T0*budget) := @ler_wpM2l R 2 (ler0n R 2) _ _ hTm.
  apply: lerD (le_trans hT2 (lexx _)) _.
  apply: (@ler_wpM2l R ((c0^-1)^+2) (sqr_ge0 _)).
  apply: (@ler_wpM2l R (3*(k%:R)^+2) (mulr_ge0 (ler0n R 3) (sqr_ge0 _))).
  exact: lerD hgB (@ler_wpM2l R D0 (sqr_ge0 _) _ _ hT2).
have [hFV [bV [hbV _]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb half
  (U r0) hVH hVM (shift H F) b hFT.1 hFT.2.
have hbV0 : 0 <= bV.
  have h := @total_integral_nonnegative R E (mu (U r0)) _ _ (hm (U r0)) (fun x => sqr_ge0 (NH (shift H F x))) hbV.
  by rewrite lee_fin in h.
pose f x := shift H F x (e l) j.
have hf : L (mu (U r0)) f.
  exact: (@giusti_10_3_square_moment_entry_bound R E m k (mu (U r0)) (hm (U r0))
    (shift H F) hFV bV (Num.sqrt bV) l j (sqrtr_ge0 _) hbV ltac:(by rewrite sqr_sqrtr)).1.
have [hWLp hDerivative] := hWT i l j.
have hbW := @giusti_10_3_hessian_component_square_bound R E n k W Leb hLeb (U r0) BT i l j hBT hWLp.
pose c := (N (mu (U r0)) (W i l j))^+2.
have [hC0 _] := @giusti_10_3_scalar_lp_quadratic_moment R E (mu (U r0)) (hm (U r0)) _ hWLp.
have [hl [hI hD]] := @giusti_10_1_translated_weak_derivative R m z (B r0) (U r0)
  hP hV eV hPM hVM mass hm0 hmP i f (W i l j) c hf hWLp hC0 hDerivative.
exists (fun x => W i l j (tau x)); split=> //; split.
- apply: (@giusti_10_3_weak_derivative_almost_agreement R m (B r0) hP hPM 1%N
    (gt_one_coordinate_multiindex i) (fun x => f (tau x)) (fun x => F x (e l) j)
    (fun x => W i l j (tau x)) (fun x => W i l j (tau x)) hD).
  - apply: (@measure_almost_everywhere_mono R E (mu (B r0)) (hm (B r0)) _ _ _
      (@measure_restrict_almost_everywhere_set R E Leb hLeb (B r0)))=> x hx.
    change (f (tau x) = F x (e l) j).
    have hX0 : U r0 (tau x) by rewrite -eV; exists x.
    have hXr : U r (tau x) := (@hVSub (tau x) hX0).2.
    by rewrite /f giusti_10_1_zero_field_on // addKr.
  apply: (@measure_almost_everywhere_mono R E (mu (B r0)) (hm (B r0)) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb (B r0)))=> x _; reflexivity.
exists c; split=> //.
by rewrite /c sqr_ge0 (le_trans hbW hBTB).
Qed.
End BoundaryBallInteriorHessian.
