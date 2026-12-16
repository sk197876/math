(** MK2, Corollary 3.17. On the compact part of the graph
    chart, bounded velocities and a Lipschitz bound on
    the metric dominate the energy difference quotients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  EuclideanHomOperator HomSpaceTopology FiniteCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ReachGraphEnergyBounds.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation NV := (inner_norm hV).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation B := (Hom V V).
Local Notation NB := (@euclidean_operator_norm R m m).
Local Notation IP := (@euclidean_inner_product R m).
Local Notation hIP := (inner_bilinear hV).

Local Lemma graph_energy_pairing_bound (T : B) u v :
  `|IP u (T v)| <= NV u*(NB T*NV v).
Proof.
apply: le_trans (inner_cauchy hV u (T v)) _.
have h0 := inner_norm_nonnegative hV u.
apply: (ler_wpM2l h0).
exact: (@hom_operator_norm_bound R V V IP IP hV hV m (@coordinate_basis R m)
  (@coordinate_basisP R m) T v).
Qed.

Lemma mk2_graph_energy_quotient_bound (g : V -> B) (x u v w : V) (s H L M : R) :
  0<=H -> 0<=L -> 0<=M -> NV u<=M -> NV v<=M -> NV w<=M ->
  0 < `|s| <= 1 ->
  NB (g x)<=H -> NB (g (x+s*:u)-g x)<=L*NV (s*:u) ->
  `|((IP (v+s*:w) (g (x+s*:u) (v+s*:w))/2)-(IP v (g x v)/2))/s|
    <= (4*L*M^+3+3*H*M^+2)/2.
Proof.
move=> hH hL hM hu hv hw /andP [hs0 hs1] hG hGD.
pose z := v+s*:w.
pose E := g (x+s*:u)-g x.
pose A := g x.
have hsN : s!=0 by rewrite -normr_gt0.
have hz : NV z<=2*M.
  apply: le_trans (inner_norm_triangle hV _ _) _.
  rewrite (real_seminorm_scale GV.1).
  have hW := ler_pM (normr_ge0 _) (inner_norm_nonnegative hV _) hs1 hw.
  by move: (lerD hv hW); rewrite mul1r mulr_natl mulr2n.
have hDiff : NB E<=L*(`|s|*M).
  move: hGD; rewrite -/E (real_seminorm_scale GV.1)=> hD.
  exact: le_trans hD (ler_wpM2l hL (ler_wpM2l (normr_ge0 _) hu)).
have hN := @euclidean_operator_norm_is_norm R m m.
have hE0 := real_seminorm_nonnegative hN.1 E.
have hA0 := real_seminorm_nonnegative hN.1 A.
have hZ0 := inner_norm_nonnegative hV z.
have hV0 := inner_norm_nonnegative hV v.
have hW0 := inner_norm_nonnegative hV w.
have h1 : `|IP z (E z)| <= (2*M)*(L*(`|s|*M)*(2*M)).
  have h := ler_pM hZ0 (mulr_ge0 hE0 hZ0) hz (ler_pM hE0 hZ0 hDiff hz).
  exact: le_trans (graph_energy_pairing_bound E z z) h.
have h2 : `|IP w (A z)| <= M*(H*(2*M)).
  have h := ler_pM hW0 (mulr_ge0 hA0 hZ0) hw (ler_pM hA0 hZ0 hG hz).
  exact: le_trans (graph_energy_pairing_bound A w z) h.
have h3 : `|IP v (A w)| <= M*(H*M).
  have h := ler_pM hV0 (mulr_ge0 hA0 hW0) hv (ler_pM hA0 hW0 hG hw).
  exact: le_trans (graph_energy_pairing_bound A v w) h.
have hEq : IP z (g (x+s*:u) z)-IP v (A v)
    = IP z (E z)+s*IP w (A z)+s*IP v (A w).
  have hZ : z-v=s*:w by rewrite /z addrAC subrr add0r.
  change (IP z (g (x+s*:u) z)-IP v (A v) =
    IP z (g (x+s*:u) z-A z)+s*IP w (A z)+s*IP v (A w)).
  rewrite (bilBr hIP).
  have hA1 : IP z (A z)-IP v (A z)=s*IP w (A z).
    by rewrite -(bilBl hIP) hZ (bilZl hIP).
  have hA2 : IP v (A z)-IP v (A v)=s*IP v (A w).
    by rewrite -(bilBr hIP) -(linB (hom_linear A)) hZ
      (linZ (hom_linear A)) (bilZr hIP).
  lra.
change (`|(IP z (g (x+s*:u) z)/2-IP v (A v)/2)/s|
    <= (4*L*M^+3+3*H*M^+2)/2).
rewrite -mulrBl !normrM !normfV (ger0_norm (@ler0n R 2)).
have hUpper : `|IP z (g (x+s*:u) z)-IP v (A v)| <= `|s|*(4*L*M^+3+3*H*M^+2).
  rewrite hEq; apply: le_trans (ler_normD _ _) _.
  apply: le_trans (lerD (ler_normD _ _) (lexx _)) _.
  rewrite !normrM.
  apply: le_trans (lerD (lerD h1 (ler_wpM2l (normr_ge0 _) h2))
    (ler_wpM2l (normr_ge0 _) h3)) _.
  suff -> : 2*M*(L*(`|s|*M)*(2*M))+`|s|*(M*(H*(2*M)))+`|s|*(M*(H*M))
      = `|s|*(4*L*M^+3+3*H*M^+2) by [].
  ring.
have hi : 0 <= `|s|^-1 by rewrite invr_ge0 normr_ge0.
have hi2 : 0 <= (2:R)^-1 by rewrite invr_ge0 ler0n.
have hBound := ler_wpM2r hi (ler_wpM2r hi2 hUpper).
apply: le_trans hBound _.
pose C := 4*L*M^+3+3*H*M^+2.
change (`|s|*C/2/`|s| <= C/2).
have hN0 : `|s|!=0 by rewrite normr_eq0.
have -> : `|s|*C/2/`|s|=(C/2)*(`|s|/`|s|) by ring.
by rewrite (mulfV hN0) mulr1.
Qed.
End ReachGraphEnergyBounds.
