import QuantumPercolation.LowerBranch

/-! The factor two in the odd-odd multiplier identity. -/
namespace QuantumPercolation
open Set LatticeProb
variable {d L : ℕ} {f : ℝ → ℂ} (X : Calculus) (ω : Config d)

theorem odd_block_identity (hd : 2 ≤ d) (hL : 1 ≤ L)
    (hf : Admissible (Icc 0 (edgeWidth d L)) f) (i j : CellIndex d) :
    (cellResolution X ω).apply _ (hf.lower_branch hd hL).bounded (delta j) i =
      2 * (latticeResolution X ω).apply _ hf.bounded
        (delta (oddEmbedding d j)) (oddEmbedding d i) := by
  let g := fun t : ℝ => f (4*d - t)
  let S := latticeResolution X ω
  let u := delta (oddEmbedding d j)
  have hg : BorelBounded g := ⟨hf.1.comp (by fun_prop : Measurable (fun t : ℝ => 4*(d:ℝ)-t)),
    1,fun _ => hf.2.1 _⟩
  have he := spectral_reflect X ω f hf.bounded hg u
  rw [show parityUnitary d u = -u from parity_delta_odd j,map_neg] at he
  have he' := congrArg (fun v : Waves (Site d) => v (oddEmbedding d i)) he
  change -(S.apply _ hf.bounded u (oddEmbedding d i)) =
    paritySign (oddEmbedding d i) * S.apply g hg u (oddEmbedding d i) at he'
  rw [paritySign,if_pos (oddEmbedding_odd i),neg_one_mul,neg_inj] at he'
  have hs : BorelBounded (fun t => f t + g t) := by
    refine ⟨hf.1.add hg.1,2,fun t => (norm_add_le _ _).trans ?_⟩
    have h1 : ‖g t‖ ≤ 1 := hf.2.1 _
    linarith [hf.2.1 t]
  have hc := lower_branch_comp hd hL hf
  have ha := spectral_square X ω _ (hf.lower_branch hd hL).bounded (by rw [hc]; exact hs) u
  simp only [hc] at ha
  change (cellResolution X ω).apply _ (hf.lower_branch hd hL).bounded
    (collectSites (oddEmbedding d) u) = collectSites (oddEmbedding d) (S.apply _ hs u) at ha
  rw [show collectSites (oddEmbedding d) u = delta j from collectSites_delta _ j,
    S.add f g hf.bounded hg hs] at ha
  rw [ha,collectSites_apply]
  change S.apply _ hf.bounded u (oddEmbedding d i) + S.apply g hg u (oddEmbedding d i) =
    2 * S.apply _ hf.bounded u (oddEmbedding d i)
  rw [← he',two_mul]

end QuantumPercolation
