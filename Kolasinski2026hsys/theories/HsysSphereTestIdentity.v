(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.6 (lem:sphere), the identity obtained by testing 2.4(1)
    with ψ(x) = ω(|x|) g(u(x)):

    - since Du ∘ Du^* is symmetric,
        Du • (Dg(u) ∘ Du) = trace(Dg(u) ∘ Du ∘ Du^* )
                          = Dg(u) • (Du ∘ Du^* );
    - by 2.1(2) (eq:notation:rank-one),
        ∫_U ω(|x|) Dg(u(x)) • (|Du|^{n-2} Du ∘ Du^* )(x) dL^n x
        - ∫_U ϱ(|x|) |Du(x)|^{n-2} g(u(x)) • Du(x)(|x|^{-1} x) dL^n x
        = ∫_U ω(|x|) H(u(x)) J u(x) • g(u(x)) dL^n x.

    The trace identity follows the text: A • B = trace(A^* ∘ B) (Federer
    1.7.9, p. 35), the cyclicity of the trace (Federer 1.4.5, p. 21, for
    endomorphisms, and [hsys_trace_comp_swap] for maps between two
    spaces), and the symmetry of Du ∘ Du^*. The three integrals are kept
    together: the first integrand minus the second is the integrand
    of the left side of 2.4(1), and the third is that of its right side.
    Their separate summability is proved in HsysSphereTest.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric HomInner AdjointUP
  Adjoint EuclideanHomInnerCharts EuclideanLebesgueDimensions MeasureUP
  MeasureRestriction MeasureIntegralUP SummableRealFunctionUP
  CoordinateProjection EuclideanCoordinateTopology
  EuclideanStiefelInnerSplitting HomInnerCoordinates
  NormHigherCurveDerivativeUP NormRegularity RealCurveDerivativeUP
  DifferentialGradientUP.
From Federer Require Import LinearBasis FiniteDualDimension Annihilator
  TraceDefinition TraceCyclic HomInnerTrace EuclideanLinearMaps.
From DPGPR Require Import DgprHomNorms.
From GT2001 Require Import SobolevVectorMaps PotentialMorreyMollification
  SobolevCutoffProduct.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts
  HsysWeakSolution HsysRadialCutoff HsysC1c HsysSphereTestFunction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TraceSwap.
Variables (K : fieldType) (h2 : (1 + 1 : K) != 0) (V W : lmodType K).
Variables (k l : nat) (e : 'I_k -> V) (f : 'I_l -> W).
Hypotheses (he : is_basis e) (hf : is_basis f).

(** Source for [hsys_trace_comp_swap]: the cyclicity of the trace,
    trace(a ∘ b) = trace(b ∘ a) for a ∈ Hom(W, V) and b ∈ Hom(V, W),
    used in the proof of Kolasiński (2026), 3.6, with V = R^n and
    W = R^{n+1}. Federer 1.4.5, p. 21, states it for V = W. Let ε and φ
    be the dual bases of the bases e of V and f of W (Federer 1.1.4,
    p. 11). Both sides equal sum_i sum_j φ_j(b(e_i)) ε_i(a(f_j)), by the
    formula trace(c) = sum_i ε_i(c(e_i)) of 1.4.5 ([trace_HomE]) and the
    expansions b(e_i) = sum_j φ_j(b(e_i)) f_j and
    a(f_j) = sum_i ε_i(a(f_j)) e_i. *)
Lemma hsys_trace_comp_swap (a : Hom W V) (b : Hom V W) :
  @trace_Hom K h2 V (Finite.clone 'I_k _) e he (hom_comp a b) =
  @trace_Hom K h2 W (Finite.clone 'I_l _) f hf (hom_comp b a).
Proof.
rewrite !trace_HomE.
have hl i : dual_basis he i (hom_comp a b (e i)) =
    \sum_j dual_basis hf j (b (e i)) * dual_basis he i (a (f j)).
  rewrite hom_compE {1}(basis_vector_expansion hf (b (e i))) !linear_sum.
  by apply: eq_bigr => j _; rewrite !linearZ.
have hr j : dual_basis hf j (hom_comp b a (f j)) =
    \sum_i dual_basis hf j (b (e i)) * dual_basis he i (a (f j)).
  rewrite hom_compE {1}(basis_vector_expansion he (a (f j))) !linear_sum.
  by apply: eq_bigr => i _; rewrite !linearZ /= mulrC.
under eq_bigr do rewrite hl.
under [RHS]eq_bigr do rewrite hr.
exact: exchange_big.
Qed.

End TraceSwap.

Section SphereIdentity.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation hH := (euclidean_hom_inner_productP R n n.+1).
Local Notation hHZ := (euclidean_hom_inner_productP R n.+1 n.+1).
Local Notation h2 := (euclidean_two_nonzero R).
Local Notation trX := (@trace_Hom R h2 X (Finite.clone 'I_n _) _ heX).
Local Notation trZ := (@trace_Hom R h2 Z (Finite.clone 'I_n.+1 _) _ heZ).
Local Notation NX := (inner_norm hX).
Local Notation dotX := (@euclidean_inner_product R n).
Local Notation dotZ := (@euclidean_inner_product R n.+1).
Local Notation dotZZ := (@euclidean_hom_inner_product R n.+1 n.+1).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation U := (hsys_ball 0 1).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation integral f a :=
  (is_measure_integral mu (real_total_integrand f) (a%:E)).

(** Source for [hsys_dot_scaler]: the bilinearity of the inner product
    of R^{n+1}, Federer 1.7.1, p. 28: z • (c w) = c (z • w). *)
Lemma hsys_dot_scaler (z w : Z) (c : R) : dotZ z (c *: w) = c * dotZ z w.
Proof.
rewrite /euclidean_inner_product mulr_sumr; apply: eq_bigr => i _.
by rewrite ffunE mulrCA.
Qed.

(** Source for [hsys_hom_inner_linear]: the bilinearity of the inner
    product • of Hom(R^n, R^{n+1}) of 2.1 (Federer 1.7.9, p. 35):
    A • (c B + C) = c (A • B) + A • C. *)
Lemma hsys_hom_inner_linear (A B C : Hom X Z) (c : R) :
  hsys_hom_inner A (c *: B + C) = c * hsys_hom_inner A B + hsys_hom_inner A C.
Proof. exact: (inner_bilinear hH).2 A c B C. Qed.

(** Source for [hsys_hom_inner_scaler]: the bilinearity of the inner
    product of Hom(R^{n+1}, R^{n+1}) of 2.1 (Federer 1.7.9, p. 35):
    F • (c S) = c (F • S). *)
Lemma hsys_hom_inner_scaler (F S : Hom Z Z) (c : R) :
  dotZZ F (c *: S) = c * dotZZ F S.
Proof.
have hb := (inner_bilinear (euclidean_hom_inner_productP R n.+1 n.+1)).2 F.
have h0 : dotZZ F 0 = 0.
  have := hb 1 0 0; rewrite scaler0 add0r scale1r => h.
  by apply: (addrI (dotZZ F 0)); rewrite addr0 -h.
by have := hb c S 0; rewrite addr0 h0 addr0.
Qed.

(** Source for [hsys_trace_identity]: Kolasiński (2026), proof of 3.6:
    since Du ∘ Du^* is symmetric, Du • (Dg(u) ∘ Du) =
    trace(Dg(u) ∘ Du ∘ Du^* ) = Dg(u) • (Du ∘ Du^* ), with A = Du(x) and
    G = Dg(u(x)). By 2.1, A • (G ∘ A) = trace(A^* ∘ G ∘ A) (Federer 1.7.9,
    p. 35, [hom_inner_trace]), which equals trace(G ∘ A ∘ A^* ) by the
    cyclicity of the trace ([hsys_trace_comp_swap]). Since S = A ∘ A^* is
    symmetric, S is an adjoint of S, so G • S = S • G = trace(S ∘ G)
    (Federer 1.7.9, p. 35, [hom_inner_adjoint_trace]), and
    trace(S ∘ G) = trace(G ∘ S) (Federer 1.4.5, p. 21, [trace_cyclic]). *)
Lemma hsys_trace_identity (A : Hom X Z) (G : Hom Z Z) :
  hsys_hom_inner A (hom_comp G A) = dotZZ G (hom_comp A (hsys_adjoint A)).
Proof.
set S := hom_comp A (hsys_adjoint A).
have hadj v z : dotX v (hsys_adjoint A z) = dotZ (A v) z.
  rewrite /hsys_adjoint hom_of_linearE.
  by rewrite (inner_adjointP hX hZ heX (hom_as_linear A)) hom_as_linearE.
have hS : is_adjoint dotZ dotZ (hom_as_linear S) (hom_as_linear S).
  move=> x y; rewrite !hom_as_linearE /S !hom_compE.
  by rewrite (inner_symmetric hZ) -!hadj (inner_symmetric hX).
have e1 : hsys_hom_inner A (hom_comp G A) =
    trX (hom_comp (hsys_adjoint A) (hom_comp G A)).
  rewrite /hsys_hom_inner /euclidean_hom_inner_product.
  rewrite (hom_inner_trace h2 hX hZ heX A (hom_comp G A)).
  by congr (trX _); apply: hom_ext => x; rewrite hom_of_linearE.
have e2 : dotZZ G S = trZ (hom_comp S G).
  rewrite (inner_symmetric hHZ) /euclidean_hom_inner_product.
  rewrite (hom_inner_adjoint_trace h2 hZ hZ heZ G hS).
  by congr (trZ _); apply: hom_ext => x; rewrite hom_of_linearE.
rewrite e1 e2 (hsys_trace_comp_swap h2 heX heZ) trace_cyclic.
by congr (trZ _); apply: hom_ext => x; rewrite !hom_compE.
Qed.

Variables (g : Z -> Z) (Dg : Z -> Hom Z Z) (u : X -> Z) (Du : X -> Hom X Z).
Variables (omega rho : R -> R).

Local Notation zeta := (fun x : X => omega (NX x)).
Local Notation psi := (fun x : X => omega (NX x) *: g (u x)).
Local Notation Dpsi := (hsys_sphere_psi_differential g Dg u Du omega rho).

(** Source for [hsys_Sigma_integrand]: Kolasiński (2026), 3.3: the
    integrand Dg(u(x)) • (|Du|^{n-2} Du ∘ Du^* )(x) of Σ_ρ(Dg). *)
Definition hsys_Sigma_integrand (x : X) : R :=
  dotZZ (Dg (u x)) (hsys_hom_norm (Du x) ^+ (n - 2) *:
    hom_comp (Du x) (hsys_adjoint (Du x))).

(** Source for [hsys_tau_integrand]: Kolasiński (2026), 3.3: the
    integrand H(u(x)) J u(x) • g(u(x)) of τ_ρ(g). *)
Definition hsys_tau_integrand (H : Z -> R) (x : X) : R :=
  H (u x) * dotZ (hsys_map_J Du x) (g (u x)).

(** Source for [hsys_beta_integrand]: Kolasiński (2026), 3.6(1): the
    integrand |Du(x)|^{n-2} g(u(x)) • Du(x)(|x|^{-1} x) of the right side
    of 3.6(1), without the factor ϱ(|x|). *)
Definition hsys_beta_integrand (x : X) : R :=
  hsys_hom_norm (Du x) ^+ (n - 2) * dotZ (g (u x)) (Du x ((NX x)^-1 *: x)).

(** Source for [hsys_sphere_left_pointwise]: Kolasiński (2026), proof of
    3.6: by the trace identity and 2.1(2) (eq:notation:rank-one) with
    grad ω(|·|)(x) = -ϱ(|x|) |x|^{-1} x,
      |Du|^{n-2} Du • Dψ = ω(|x|) Dg(u) • (|Du|^{n-2} Du ∘ Du^* )
                          - ϱ(|x|) |Du|^{n-2} g(u) • Du(|x|^{-1} x). *)
Lemma hsys_sphere_left_pointwise (x : X) :
  hsys_hom_norm (Du x) ^+ (n - 2) * hsys_hom_inner (Du x) (Dpsi x) =
  zeta x * hsys_Sigma_integrand x - rho (NX x) * hsys_beta_integrand x.
Proof.
rewrite /hsys_sphere_psi_differential /gt_7_5_cutoff_product_differential.
rewrite hsys_hom_inner_linear hsys_trace_identity.
have er : hom_comp (scalar_coefficient_linear_map (g (u x)))
    (hsys_radial_differential (fun t => - rho t) 0 x) =
    dgpr_rank_one (hsys_radial_differential (fun t => - rho t) 0 x)
      (g (u x)).
  by apply/hom_ext => w; rewrite hom_compE dgpr_rank_oneE.
rewrite er /hsys_hom_inner (inner_symmetric hH).
rewrite (hsys_rank_one_gradient (g := - rho (NX x) *: ((NX x)^-1 *: x))).
  rewrite /hsys_Sigma_integrand /hsys_beta_integrand hsys_hom_inner_scaler.
  rewrite linearZ hsys_dot_scaler; ring.
move=> w; rewrite (hsys_omega_radial_gradient rho x w).
exact: euclidean_inner_symmetric.
Qed.

(** Source for [hsys_sphere_right_pointwise]: Kolasiński (2026), proof
    of 3.6: H(u(x)) J u(x) • ψ(x) = ω(|x|) H(u(x)) J u(x) • g(u(x)). *)
Lemma hsys_sphere_right_pointwise (H : Z -> R) (x : X) :
  H (u x) * dotZ (hsys_map_J Du x) (psi x) = zeta x * hsys_tau_integrand H x.
Proof. by rewrite hsys_dot_scaler mulrCA. Qed.

Variables (h : R) (H : Z -> R) (a b : R).
Hypothesis hg : hsys_C1c g Dg.
Hypothesis hn2 : (2 <= n)%N.
Hypothesis hW : hsys_weak_solution h H u Du.
Hypotheses (ha : 0 < a) (hb : b < 1).
Hypothesis homega : norm_class_all_orders (@scalar_absolute_value_norm R)
  (@scalar_absolute_value_norm R) (fun _ => True) (omega : R^o -> R^o).
Hypothesis hd : forall t, has_real_curve_derivative omega t (- rho t).
Hypothesis hz : forall t, b <= t -> omega t = 0.
Hypothesis hc : forall t, t <= a -> omega t = omega 0.
Hypothesis homegaB : exists M : R, forall t, `|omega t| <= M.

(** Source for [hsys_sphere_three_integrals]: Kolasiński (2026), proof
    of 3.6: testing 2.4(1) with ψ and using 2.1(2) gives
      ∫_U ω(|x|) Dg(u(x)) • (|Du|^{n-2} Du ∘ Du^* )(x) dL^n x
      - ∫_U ϱ(|x|) |Du(x)|^{n-2} g(u(x)) • Du(x)(|x|^{-1} x) dL^n x
      = ∫_U ω(|x|) H(u(x)) J u(x) • g(u(x)) dL^n x;
    the left side is stated as one integral, the separate summability of
    its two terms being proved in HsysSphereTest.v. *)
Theorem hsys_sphere_three_integrals :
  exists A0 : R,
    integral (fun x => zeta x * hsys_Sigma_integrand x -
      rho (NX x) * hsys_beta_integrand x) A0 /\
    integral (fun x => zeta x * hsys_tau_integrand H x) A0.
Proof.
have [hpsi hbd] := hsys_sphere_psi hg hn2 hW ha hb homega hd hz hc homegaB.
have [A0 [h1 h2]] := hW.2.2 _ _ hpsi hbd.
exists A0; split.
  have e : (fun x => hsys_hom_norm (Du x) ^+ (n - 2) *
      hsys_hom_inner (Du x) (Dpsi x)) = (fun x => zeta x *
      hsys_Sigma_integrand x - rho (NX x) * hsys_beta_integrand x).
    by apply: funext => x; exact: hsys_sphere_left_pointwise.
  by rewrite -e.
have e : (fun x => H (u x) * dotZ (hsys_map_J Du x) (psi x)) =
    (fun x => zeta x * hsys_tau_integrand H x).
  by apply: funext => x; exact: hsys_sphere_right_pointwise.
by rewrite -e.
Qed.

End SphereIdentity.
