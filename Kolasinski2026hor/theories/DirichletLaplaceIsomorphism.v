(** MK2, Lemma 6.11, p. 18, (2). The signed Laplace solution
    provides the inverse of the initial operator on Sobolev
    classes. Its a priori estimate follows from uniqueness. *)
From mathcomp Require Import all_boot all_order all_algebra finmap generic_quotient
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Bilinear GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerProductUP InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP Hom CurrentMapDifferential EllipticSystemForms SubspaceCarrier ModuleQuotient
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureSubsetIntegral RestrictedIntegralIdentity SubsetIntegralAlmostZero RestrictedAlmostEverywhere
  SummableRealFunctionUP BorelRegularMeasureUP TopologicalBorel TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import SobolevNormQuotient.
From MK2 Require Import Ellipticity.
From MK2 Require Import DirichletSobolevSpace DirichletSobolevJets DirichletLoadSpace
  DirichletLaplaceKernel DirichletVanishingJets DirichletLaplaceTransfer.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope quotient_scope.

Section DirichletLaplaceIsomorphism.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm0 := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x) (hB : borel_set U).
Variables p mass : R.
Hypotheses (hp : 2 <= p) (hM : 0 < mass) (hV : Leb U=mass%:E) (hDim : (0 < m)%N).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hm0 U).
Hypothesis hVol : mu setT=mass%:E.
Hypothesis hp1 : 1 < p.
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation F := (GRing.Lmodule.clone R (E -> Y) _).
Local Notation G := (@mk2_6_11_sobolev_gradient R m k).
Local Notation S := (@mk2_6_11_sobolev_subspace R m k U hU p mass hp1 (ltW hM) hVol).
Local Notation W := (subspace_space S).
Local Notation value := (@subspace_val R V S).
Local Notation ws := (@mk2_6_11_sobolev_representative_norm R m k U hU p mass hp1 (ltW hM) hVol).
Local Notation hws := (@mk2_6_11_sobolev_representative_norm_laws R m k U hU p mass hp1 (ltW hM) hVol).
Local Notation ker := (@gt_7_5_seminorm_kernel R W ws hws).
Local Notation Xq := (@mk2_6_11_sobolev_space R m k U hU p mass hp1 (ltW hM) hVol).
Local Notation Yq := (@mk2_6_11_load_space R E k mu p hm (ltW hp1)).
Local Notation proj := (@quotient_projection R W ker).
Local Notation lc f hf := (@mk2_6_11_load_class R E k mu p hm (ltW hp1) f hf).
Local Notation lcP := (@mk2_6_11_load_coordinates R E k mu p).
Local Notation H0 := (@mk2_6_5_laplacian_form R m k).
Local Notation NS := (@mk2_6_11_sobolev_space_norm R m k U hU p mass hp1 (ltW hM) hVol).
Local Notation NL := (@mk2_6_11_load_norm R E k mu p hm (ltW hp1)).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation D phi := (@current_map_differential R m k U phi).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Sub g a := (is_measure_subset_integral Leb U (real_total_integrand g) a%:E).
Variable L : Hom Xq Yq.
Variable density : W -> F.
Hypothesis hDensity : forall w, lcP (density w).
Hypothesis hOp : forall w, L (proj w)=lc (density w) (hDensity w).
Hypothesis hWeak : forall w phi, is_elliptic_system_test U phi -> exists s : R,
  is_elliptic_energy U (fun _ => H0) (D phi) (G (value w)) (-s) /\ Sub (fun x => dotY (phi x) (density w x)) s.

Theorem mk2_6_11_initial_laplace_isomorphism C :
  (forall f : F, lcP f -> exists w : W, ws w <= C*N (fun x => NY (f x)) /\
    forall phi, is_elliptic_system_test U phi -> exists s : R,
      I (fun x => dotH (G (value w) x) (D phi x)) s /\ I (fun x => -dotY (f x) (phi x)) s) ->
  (forall f : Yq, exists z : Xq, L z=f) /\ forall z, NS z <= C*NL (L z).
Proof.
move=> hSolve.
have hUM := borel_regular_borel_measurable hm0 (euclidean_lebesgue_borel_regular R m) hB.
have hNorm z : NS (proj z)=ws z := @gt_7_5_quotient_norm_projection R W ws hws z.
have hOnto f : exists z : Xq, L z=f /\ NS z <= C*NL f.
  pose g := @mk2_6_11_load_value R E k mu p hm (ltW hp1) f.
  pose hg := @mk2_6_11_load_value_coordinates R E k mu p hm (ltW hp1) f.
  have [w [hW hEq]] := hSolve _ hg.
  have hAE := @mk2_6_11_laplace_density_eq R m k U hU hUM (G (value w)) g (density w) hEq (hWeak w).
  have hLC := (@mk2_6_11_load_class_eq R E k mu p hm (ltW hp1) g (density w) hg (hDensity w)).2 hAE.
  have hRep : lc g hg=f := @mk2_6_11_load_classK R E k mu p hm (ltW hp1) f.
  have hFN := @mk2_6_11_load_normE R E k mu p hm (ltW hp1) g hg.
  exists (proj w); split.
  - exact: eq_trans (hOp w) (eq_trans (esym hLC) hRep).
  rewrite hRep in hFN.
  by rewrite hNorm hFN.
have hZero z : L z=0 -> z=0.
  have h0 := @mk2_6_11_load_coordinates_zero R E k mu p hm (ltW hp1).
  have e0 : lc (0:F) h0=0.
    rewrite /mk2_6_11_load_class.
    have e : @subspace_lift R F (@mk2_6_11_load_subspace R E k mu p hm (ltW hp1)) 0 h0=0.
      by apply: subspace_val_injective; rewrite subspace_liftE linear0.
    by rewrite e linear0.
  rewrite -[z]quotient_projection_surjective=> hz.
  pose w := repr z.
  rewrite hOp -e0 in hz.
  have hAE := (@mk2_6_11_load_class_eq R E k mu p hm (ltW hp1) (density w) 0 (hDensity w) h0).1 hz.
  have hOn := (@restricted_almost_everywhere_iff R E Leb U _).1 hAE.
  have hNull phi : is_elliptic_system_test U phi -> I (fun x => dotH (G (value w) x) (D phi x)) 0.
    move=> hPhi.
    have [s [hs hS]] := hWeak w hPhi.
    have hZ : Sub (fun x => dotY (phi x) (density w x)) 0.
      apply: (@subset_integral_almost_zero R E Leb hm0 U (real_total_integrand (fun x => dotY (phi x) (density w x)))).
      apply: (@measure_almost_everywhere_on_implication R E Leb U _).2.
      apply: (@measure_almost_everywhere_mono R E Leb hm0 _ _ _ hOn)=> x hx hxU.
      have e : density w x=0 := hx hxU.
      apply/real_total_integrand_graph.
      by rewrite e (bil0r (inner_bilinear hY)).
    have eS : s=0 := EFin_inj (measure_integral_unique hS hZ).
    rewrite eS oppr0 /is_elliptic_energy in hs.
    have e : (fun x : E => elliptic_form_value H0 (D phi x) (G (value w) x)) = fun x => dotH (G (value w) x) (D phi x).
      by apply: funext=> x; rewrite mk2_6_5_laplacian_form_value (inner_symmetric hH).
    rewrite e in hs.
    exact: (@restricted_integral_zero_extension_iff R E Leb hm0 U _ 0 hUM).2 hs.
  have [hu [hG _]] := @mk2_6_11_sobolev_jet_properties R m k U hU p (value w) (subspace_valP w).
  have hZ := @mk2_6_11_laplace_zero_load_gradient R m k U hU hUM p mass hp (ltW hM) hVol
    (@mk2_6_11_sobolev_value R m k (value w)) (G (value w)) hu hG hNull.
  have hN := @mk2_6_11_zero_gradient_sobolev_norm R m k U hU hB p mass hDim hp1 hM hV hVol w hZ.
  change (proj w=0).
  rewrite -(linear0 proj) quotient_projection_eq subr0.
  exact: hN.
have hInj : injective L.
  move=> x y e; apply: subr0_eq; apply: hZero.
  by rewrite linearB /= e subrr.
split.
- by move=> f; have [z [hz _]] := hOnto f; exists z.
move=> z.
have [w [hw hn]] := hOnto (L z).
by rewrite (hInj _ _ hw) in hn.
Qed.
End DirichletLaplaceIsomorphism.
