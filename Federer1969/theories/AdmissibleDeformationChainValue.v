(** Federer (1969), 4.2.2, p. 397: the u deformation chain
      H_u(f,g)T = lim_{r->0+} h#([0,1] x (T restricted to U_r))
    in F_{m+1}(R^k), h the affine homotopy from f to g, with
      M[H_u(f,g)T] <= ||T||(|g - f| u^-m).
    The value has degree 1 + m, the degree of the affine chain of
    4.1.14 in the library.  The integral ||T||(|g - f| u^-m) is the
    upper integral against ||T|| of the total real function
    |g(x) - f(x)| ((u x)^-1)^m; its values on {u = 0} are irrelevant since
    ||T||{u = 0} = 0.
    Divergence: Federer estimates the Cauchy differences by the integral
    over {u < r}; we use {s < u <= r} = U_s - U_r
    (AdmissibleDeformationChainLimit.v), as for f_{#u}T in
    AdmissibleDeformationPushforwardValue.v.  The limit is unaffected. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws SmoothCompactSet MetricClosedBalls
  EuclideanNormClosedBalls CurrentDomain CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  NormalCurrentsUP FlatCurrentsUP CurrentMeasurableRestriction CurrentSlicesUP
  MeasureUP MeasureBasic MeasureIntegralBounds MeasureDensity
  SummableRealFunctionUP AdmissibleDeformationUP AdmissibleDeformationLimit
  AdmissibleDeformationChainImage AdmissibleDeformationChainLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationChainValue.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation UT := (current_domain R n Full).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation D := (fun p => @current_space R h2 k FullY hFullY p).
Local Notation MY := (fun p => @CurrentMass.value R h2 k p FullY hFullY).
Local Notation U u r := (@current_slice_strict_superlevel R n Full u r).
Local Notation Tr u hu m T hT r :=
  (@current_measurable_restriction R h2 n m Full hFull T hT.1.1.1 (U u r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u
      (@admissible_weight_continuous R n u hu) m T hT.1.1.1 r)).

(** Source for [admissible_degree_deformation_chain]: the u deformation
    chain H_u(f,g)T = lim_{r->0+} h#([0,1] x (T restricted to U_r)) of
    Federer 4.2.2, p. 397, for T in N_m(R^n) with ||T||{u = 0} = 0 and
    ||T||(u^-m) < oo. *)
Definition admissible_degree_deformation_chain (u : X -> R)
    (hu : is_admissible_weight u) (f g : X -> Y)
    (hf : is_admissible_function u f) (hg : is_admissible_function u g)
    (m : nat) (T : C m) (hT : is_admissible_degree_current u T) :
    D (1 + m)%N :=
  admissible_limit (fun r =>
    @admissible_chain_image R h2 n k u hu f g hf hg m (Tr u hu m T hT r)).

(** Source for [admissible_deformation_chain]: H_u(f,g)T for an m
    dimensional u admissible current T, Federer 4.2.2, p. 397. *)
Definition admissible_deformation_chain (u : X -> R)
    (hu : is_admissible_weight u) (f g : X -> Y)
    (hf : is_admissible_function u f) (hg : is_admissible_function u g)
    (m : nat) (T : C m) (hT : is_admissible_current u T) : D (1 + m)%N :=
  admissible_degree_deformation_chain hu hf hg (admissible_current_degree hT).

Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Variables f g : X -> Y.
Hypothesis hf : is_admissible_function u f.
Hypothesis hg : is_admissible_function u g.
Variable m : nat.
Variable T : C m.
Hypothesis hT : is_admissible_degree_current u T.
Local Notation mu :=
  (@NormalisedCurrent.measure R h2 n m Full hFull T hT.1.1.1).
Local Notation chain := (@admissible_chain_image R h2 n k u hu f g hf hg m).
Local Notation H := (admissible_degree_deformation_chain hu hf hg hT).

(** Source for [admissible_degree_deformation_chain_limit]: H_u(f,g)T
    is the mass limit of h#([0,1] x (T restricted to U_r)) as r -> 0+,
    it is a flat chain, and M[H_u(f,g)T] <= ||T||(|g - f| u^-m),
    Federer 4.2.2, p. 397. *)
Theorem admissible_degree_deformation_chain_limit :
  [/\ is_admissible_limit (fun r => chain (Tr u hu m T hT r)) H,
    @is_flat_current R h2 k (1 + m)%N FullY hFullY H &
    (MY (1 + m)%N H <=
      measure_upper_integral mu (real_total_integrand (fun z : UT =>
        (NY (g (set_val z) - f (set_val z)) *
          admissible_weight_power u m (set_val z))%R)))%E].
Proof.
have [c hc] := admissible_chain_ball hf hg hT.
have [S [hSflat hSlim]] := @admissible_chain_image_limit_exists R h2 n k u hu
  f g hf hg m T hT c hc.
have hEq : H = S by exact: admissible_limit_eq hSlim.
rewrite hEq; split=> //.
  by exists (@Build_smooth_compact_set R Y NY
    (inner_norm_real_norm (@euclidean_inner_productP R k)) FullY
    (metric_closed_ball (0 : real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R k))) c)
    (fun _ _ => I) (@euclidean_norm_closed_ball_compact R k 0 c)).
apply: (admissible_limit_mass_bound hSlim ltr01)=> r hr _.
rewrite -(@admissible_chain_density_total R h2 n k u f g m T hT).
pose hm := @admissible_chain_density_measure R h2 n k u hu f g m T hT.
apply: le_trans (@admissible_chain_restriction_mass R h2 n k u hu f g hf hg m
  T hT (U u r) (@current_slice_strict_superlevel_measurable R h2 n Full hFull
    u (@admissible_weight_continuous R n u hu) m T hT.1.1.1 r) r hr
  (@subset_refl _ _)) _.
exact: (measure_mono hm (@subsetT _ _)).
Qed.
End AdmissibleDeformationChainValue.
